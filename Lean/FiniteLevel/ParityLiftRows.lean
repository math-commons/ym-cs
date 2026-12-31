import ParityLiftTree
import GaugeEstimate
/-!
# A uniform bound on the unrotated linear response
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open Cells Schur.Estimate LatticePaths Prediction
open YMCS.Ward.Path YMCS.HighForm.Series
variable {M : Shape} {l : ℕ+} {r c β τ : ℝ} {A : Field (fine l M) → ℝ}
    {B : Branch l M β τ A} {P : Potential l M} {S : EdgeRows l M}
    (hr : 0 ≤ r) (q : Representative B P S r c)

include hr q in
theorem response_test (i : Edge l M) (k : Axis) (u : Row M) :
    |fill (response B (assemble M u)) i k| ≤ (1 + 6*l.val)*c*‖u‖ := by
  have k₁ := potential_test hr q k u i.1
  have k₂ := potential_test hr q k u (step i.1 i.2)
  have e := row_test hr q i k u
  rw [q.identity] at e
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp k₁).1,(abs_le.mp k₁).2,
    (abs_le.mp k₂).1,(abs_le.mp k₂).2,(abs_le.mp e).1,(abs_le.mp e).2]

def BoundedLift (l : ℕ+) (τ K : ℝ) :=
  ∀ {n : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
    Inputs.Stage l τ n (fine l M) β C A → ∀ (B : Branch l M β τ A)
      (i : Edge l M) (k : Axis) (u : Row M),
    |fill (response B (assemble M u)) i k| ≤ K * ‖u‖

include hr in
theorem bounded_of_smooth {Z : ℝ} (h : 0 ≤ Z) (a : Smooth l τ r (Z/l.val)) :
    BoundedLift l τ (7*Z) := by
  intro n M β C A st B i k u
  obtain ⟨P,S,b⟩ := a st B
  refine (response_test hr b i k u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have t : 1 ≤ (l.val:ℝ) := by exact_mod_cast l.pos
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith

#print axioms response_test
#print axioms bounded_of_smooth
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
end
