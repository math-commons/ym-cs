import DualShift
/-!
# Sum the adjoint and forward errors on one column
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace LocalDet
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
open WilsonFree
variable {N : Shape}

open Vacuum (defect)
open Ward.Path RootCount

def adjointCost : ℝ := dualCost * price 4 1 0 * price 4 tailRate 0

lemma adjointCost_pos : 0 < adjointCost :=
  mul_pos (mul_pos dualCost_pos (price_pos (by norm_num))) (price_pos tail_pos)

lemma adjoint_sum {U : Field N} {j : State N} {D : ℝ} (h : Envelope U j D)
    (p : Fin 4) :
    (∑ i, ‖((delta U p)ᴴ * base N) i j‖) ≤ adjointCost * √D := by
  have q := dualCost_pos
  have r := price_pos (by norm_num : (0:ℝ)<1)
  unfold adjointCost
  rw [mul_right_comm _ (price 4 tailRate 0)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (site_shell tail_pos j) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_apply]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun b _ => adjoint_term h p i b).trans ?_)
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (site_shell (by norm_num : (0:ℝ)<1) i)
    (by positivity)).trans_eq (by ring)

lemma adjoint_weight {U : Field N} {j : State N} {D : ℝ} (h : Envelope U j D)
    (p : Fin 4) :
    weight ((delta U p)ᴴ * base N) j ≤ adjointCost^2 * D := by
  have s := pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) (adjoint_sum h p) 2
  rw [mul_pow,Real.sq_sqrt h.pos] at s
  exact (sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _).trans s

lemma forward_weight {U : Field N} {j : State N} {D : ℝ} (h : Envelope U j D)
    (p : Fin 4) :
    weight (delta U p * basis N) j ≤ total^2 * D := by
  have a : ∑ i, ‖err U i j p‖ ≤ total * √D := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (row_sum j) (Real.sqrt_nonneg _))
    rw [sum_mul]
    exact sum_le_sum fun i _ => (row_control h i).each p
  have s := pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) a 2
  rw [mul_pow,Real.sq_sqrt h.pos] at s
  exact (sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _).trans s

end LocalDet

#print axioms LocalDet.adjointCost_pos
#print axioms LocalDet.adjoint_sum
#print axioms LocalDet.adjoint_weight
#print axioms LocalDet.forward_weight

end FiveBox
end YMCS.Marked.FiniteLevel
