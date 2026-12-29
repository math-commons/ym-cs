import PatchAtlas

/-!
# The projected plaquette and its exact linear term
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


def phase (a : Axis) : ℂ := if a = 1 then 1 else -Complex.I

def selectCol (a : Axis) : Color := if a = 0 then 0 else 1

def secondPhase (a : Axis) : ℂ := if a = 2 then phase a else -phase a

def component (t : ℝ) (a : Axis) (B : Block) :=
  (phase a / t) * B 0 (selectCol a) +
    (secondPhase a / t) * B 1 (1 - selectCol a)

lemma component_add (t : ℝ) (a : Axis) (X Z : Block) :
    component t a (X + Z) = component t a X + component t a Z := by
  unfold component
  simp only [Matrix.add_apply];ring

lemma component_neg (t : ℝ) (a : Axis) (X : Block) :
    component t a (-X) = -component t a X := by
  unfold component
  simp only [Matrix.neg_apply];ring

lemma component_one (t : ℝ) (a : Axis) : component t a 1 = 0 := by
  fin_cases a <;> norm_num [component,selectCol,phase,secondPhase,Matrix.one_apply,show (0:Axis) ≠ 2 by decide]
  ring

lemma algebra_component {t : ℝ} (h : 0 < t) (a : Axis) (x : Axis → ℝ) :
    component t a (Vacuum.algebra ((t/2) • x)) = x a := by
  have g : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'
  rcases show a=0 ∨ a=1 ∨ a=2 by fin_cases a <;> decide with rfl|rfl|rfl <;>
    norm_num [component,selectCol,phase,secondPhase,Vacuum.algebra,
    show (1:Axis) ≠ 2 by decide,
    show (0:Axis) ≠ 2 by decide,show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide] <;>
    field_simp
  · linear_combination -2*(x 0:ℂ) * Complex.I_sq
  · ring
  · linear_combination -2*(x 2:ℂ) * Complex.I_sq

lemma read_jet {X : ℝ → Block} {B : Block} (v : Prediction.Jet X B)
    (r : ℝ) (a : Axis) :
    HasDerivAt (fun t => component r a (X t)) (component r a B) 0 :=
  ((v.2 _ _).const_mul _).add ((v.2 _ _).const_mul _)

def faceRead (p : Setup l τ k) (x : Site M) (i j a : Axis) (U : Field M) :=
  component p.t a (Torus.face U x i j).val

lemma face_flat (p : Setup l τ k) (x : Site M) (i j a : Axis) :
    ZeroIfFlat (faceRead p x i j a) := by
  intro U e
  rw [faceRead,e]
  exact component_one _ _

#print axioms component_add
#print axioms component_neg
#print axioms component_one
#print axioms algebra_component
#print axioms read_jet
#print axioms face_flat

end YMCS.Marked.XJ.Match.Compatible.LocalLift
