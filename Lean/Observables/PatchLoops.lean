import PatchQuadratic

/-!
# Accumulating the projected plaquette and paying once for its endpoint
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


def LoopTests (p : Setup l τ k) (R : ℕ → ClassicalLift.Stage (AngleSlot N))
    (V : ∀ i, Field N → AngleSlot (R i).M → ℝ) (C D q K : ℝ) (d : ℕ) :=
  CoreTests p R V C D q K d ∧ ∀ n ≤ d, ∀ a x i j,
    FaceSum p R V (ClassicalLift.localWeight (R n) p.s₂.disk.data.pos x) C (fun _ => K) n
      (fun U => ((R n).b^2) • faceRead p x i j a (view p (V n) U))

def loopCost (p : Setup l τ k) (C D q : ℝ) :=
  max (linkFee C D q) (C + localFee p * (linkFee C D q)^2)

theorem LoopTests.cascade (e : LoopTests p R₁ V₁ C₀ D₀ q₀ K₀ d₁) (g : Continuation.Gate p.t)
    (single : SingleChart p.t) (narrow : Narrow l p.t) (hl : 2 ≤ l.val)
    (c : 0 ≤ C₀) (d : 0 ≤ D₀) (b : ∀ n ≤ d₁, (R₁ n).b = (l.val:ℝ)^n) :
    Cascade p.s₂.disk.data.pos l (loopCost p C₀ D₀ q₀) K₀ (p.t/2) d₁ R₁ := by
  have u := (e.1.potential b).result hl c d e.1.allowed
  refine ⟨fun n h => enlarge (u n h) (le_max_left ..),b,?_⟩
  intro n h a x i j
  obtain ⟨G,E,v,z,s⟩ := (e.2 n h a x i j).charge g (fun m w => e.1.read m (w.le.trans h))
  obtain ⟨Z,t,r⟩ := endpoint (e.1.read n h) single narrow
    (c.trans (link_fee_large c ..)) (u n h) x i j a
  refine ⟨G+Z,E,?_,((addCost _ _ _).trans (add_le_add v t)).trans (le_max_right ..),z⟩
  rw [add_right_comm G Z]
  apply chart_unique (chart_scale ((e.1.read n h).turn a x i j) _)
  intro u y h
  rw [map_add,s u y h,r u y h]
  simp only [smul_sub]
  abel

#print axioms LoopTests.cascade

end YMCS.Marked.XJ.Match.Compatible.LocalLift
