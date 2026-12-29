import PatchProject

/-!
# The first variation of a plaquette is exactly the ordinary curl
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {α : Type} {m n q : ℕ} {i j : Color}

variable {R : Family p α} {f g : Scalars R} {A B C D : Blocks R} {U V W Z : Spins R}

variable {K L : Spins R}

variable {G : α → Shape}

variable {x y z : Points G} {P : Fields R G} {b c : Dir}

variable {s t w : List Dir}

variable {ι : Type} [Fintype ι] {z₁ : ι → ℂ} {F₁ : ι → Spins R}

variable {x₁ : Points (nextGrid l G)} {P₁ : Fields R (nextGrid l G)}

variable {a₀ : ℝ}

variable {h : 4 ≤ l.val}

open scoped NNReal YMCS.AbsoluteSeries
variable {M : Shape} {x₀ : Site M} {r : ℝ} {hr : 0 ≤ r}
variable {d₀ z₀ : Series (AngleSlot M)}

variable {E : Angles R G}

variable {N : Shape} {d₁ : ℕ} {C₀ a₁ : ℝ}
variable {T : Field N → Field M} {J : Field N → AngleSlot M → ℝ}
variable {v₀ : Axis → ℝ}

open YMCS.Torus.Prediction

variable {J₁ : Field N → AngleSlot (Cells.fine (dilation l d₁) N) → ℝ}
variable {X₁ : Axis → Links (Cells.fine (dilation l d₁) N) (Series (AngleSlot N))}

open YMCS.Ward.Curvature
variable {K₀ : ℝ}

variable {L₀ : Atlas l N}

variable {D₀ q₀ : ℝ}

variable {Y₀ : Field M → ℝ} {β₀ : ℝ}

open YMCS.AbsoluteSeries YMCS.RowSubstitution
variable {R₀ : ClassicalLift.Stage (AngleSlot N)} {W₀ : Weight (AngleSlot N →₀ ℕ)}
variable {V₀ : Field N → AngleSlot R₀.M → ℝ}
variable {g₀ : Field N → ℂ} {F₀ G₀ : Series (AngleSlot N)}

variable {R₁ : ℕ → ClassicalLift.Stage (AngleSlot N)}
variable {V₁ : ∀ i, Field N → AngleSlot (R₁ i).M → ℝ}
variable {d₂ : ℕ}

variable {V₂ : Views l N} {T₂ : Field N → Field (Cells.fine (dilation l d₁) N)}
variable {Y₂ : Field (Cells.fine (dilation l d₁) N) → ℝ}

open YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation


def tangentAt (p : Setup l τ k) (v : AngleSlot M → ℝ) (e : Site M × Axis) :=
  Vacuum.algebra ((p.t/2) • (fun a => v (e,a)))

lemma link_jet (p : Setup l τ k) (v : AngleSlot M → ℝ) (e : Site M × Axis) :
    Prediction.Jet (fun t : ℝ => (expPoint p.t (t • v) e).val) (tangentAt p v e) := by
  let a : Angular.R := (p.t/2) • (fun i => v (e,i))
  have b (t : ℝ) : expPoint p.t (t • v) e = Angular.put (t • a) := by
    change Angular.put (atField (p.t/2) (t • v) e) = _
    congr 1
    funext i
    change p.t/2 * (t * v (e,i)) = t * (p.t/2 * v (e,i))
    ring
  simp only [b]
  exact Colour.move_jet (WithLp.toLp 2 a)

lemma face_jet (p : Setup l τ k) (v : AngleSlot M → ℝ) (x : Site M) (i j a : Axis) :
    HasDerivAt (fun t : ℝ => faceRead p x i j a (expPoint p.t (t • v)))
      (((v ((x,i),a) : ℂ) + v ((Torus.step x i,j),a)) -
        v ((Torus.step x j,i),a) - v ((x,j),a)) 0 := by
  let u := link_jet p v
  have h := read_jet (Prediction.prod (Prediction.prod (Prediction.prod
    (u (x,i)) (u (Torus.step x i,j))) (Prediction.inverse (u (Torus.step x j,i))))
    (Prediction.inverse (u (x,j)))) p.t a
  simp only [component_add,component_neg,tangentAt,algebra_component p.pos] at h
  simp only [sub_eq_add_neg]
  exact h

def discrepancy (p : Setup l τ k) (x : Site M) (i j a : Axis) (U : Field M) :=
  turnEntry (selectAngles p) a x i j U - faceRead p x i j a U

lemma discrepancy_zero (h : SingleChart p.t) (x : Site M) (i j a : Axis) :
    discrepancy p x i j a 1 = 0 := by
  have w : selectAngles p (1 : Field M) = 0 := by
    rw [← Continuation.exp_zero p.t]
    exact select_on h _ (by rw [norm_zero];exact p.room.live.le)
  have b := face_flat p x i j a 1 (flat (frame_self _))
  simp [discrepancy,turnEntry,angleEntry,w,b]

lemma discrepancy_slope (h : SingleChart p.t) (x : Site M) (i j a : Axis) :
    TestSlope p (discrepancy p x i j a) := by
  intro k
  let v := Ward.Scalar.basis k
  let z := ((v ((x,i),a) : ℂ) + v ((Torus.step x i,j),a)) -
    v ((Torus.step x j,i),a) - v ((x,j),a)
  have t : Tendsto (fun s : ℝ => s • v) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α:=ℝ) (x:=𝓝 0)).smul (tendsto_const_nhds (x:=v))
  have u : HasDerivAt (fun s : ℝ => turnEntry (selectAngles p) a x i j
      (expPoint p.t (s • v))) z 0 := by
    have e : HasDerivAt (fun s : ℝ => (s:ℂ)*z) z 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x:=(0:ℝ))).mul_const z
    apply e.congr_of_eventuallyEq
    filter_upwards [t.norm.eventually (ge_mem_nhds (by simpa using p.room.live))] with s q
    simp only [turnEntry,angleEntry,select_on h _ q,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul]
    unfold z
    simp only [Prediction.d,Torus.step]
    ring
  have e := u.fun_sub (face_jet p v x i j a)
  rw [show z - _ = (0 : ℂ) from sub_self z] at e
  exact e

#print axioms link_jet
#print axioms face_jet
#print axioms discrepancy_zero
#print axioms discrepancy_slope

end YMCS.Marked.XJ.Match.Compatible.LocalLift
