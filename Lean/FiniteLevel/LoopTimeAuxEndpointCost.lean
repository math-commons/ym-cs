import LoopTimeAuxPorts
/-!
# The entire cofactor response costs at most nine in spin contractions
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Charge
open scoped MatrixOrder Matrix.Norms.L2Operator
open YMCS.StripPrice.Cut (frame Frame)
open WilsonSlice (Mat)
variable {I : Type} [Fintype I] [DecidableEq I] {A P S : Mat I} {c : ℝ}

namespace Aux

variable {n : ℕ} (x y : X I) (s t r : T n)

lemma one_norm : ‖(1 : Mat (Many I))‖ ≤ 1 :=
  projection_norm _ (by simp)

lemma setup_bound :
    ‖firstLeg x s r‖ * ‖secondLeg x s r‖ ≤ if r=s then (3:ℝ) else 1 := by
  by_cases h : r = s
  · cases x with
    | inl i =>
      simp only [firstLeg,secondLeg,pulseAt,if_pos h,lead,rightAt,one_up]
      exact (mul_le_mul one_norm (first_negative _) (norm_nonneg _) zero_le_one).trans
        (by norm_num)
    | inr i =>
      simp only [firstLeg,secondLeg,pulseAt,if_pos h,lead,rightAt,one_up]
      exact (mul_le_mul (first_bound _) one_norm (norm_nonneg _) (by norm_num)).trans
        (by norm_num)
  simp only [firstLeg,secondLeg,pulseAt,if_neg h,one_up]
  exact mul_le_one₀ one_norm (norm_nonneg _) one_norm

theorem endpoint_cost :
    (∏ r, ‖lastLeg y t r‖ * (‖firstLeg x s r‖ * ‖secondLeg x s r‖)) ≤ 9 := by
  calc
    _ ≤ ∏ r : T n, (if r=t then (3:ℝ) else 1) * (if r=s then (3:ℝ) else 1) := by
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro r _
      exact mul_le_mul (last_pulse y t r) (setup_bound x s r) (by positivity)
        (by split <;> norm_num)
    _ = 9 := by rw [Finset.prod_mul_distrib]; norm_num

end Aux
end Charge

#print axioms Charge.Aux.one_norm
#print axioms Charge.Aux.setup_bound
#print axioms Charge.Aux.endpoint_cost

end YMCS.Torus.WilsonLoop.Time
