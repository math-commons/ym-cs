import DualComparison
/-!
# Exponential decay of the free output columns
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

lemma shift_decay {j b a : State N} (h : dist (site b) (site a) ≤ 1) :
    exp (-rate * dist (site a) (site j)) ≤
      exp (-rate * dist (site b) (site j)) * exp rate := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  nlinarith [dist_triangle (site b) (site a) (site j),rate_pos]

def outputCost : ℝ := 500 * exp rate * (exp 1 * price 4 1 0)

lemma outputCost_pos : 0 < outputCost :=
  mul_pos (by positivity) (mul_pos (exp_pos _) (price_pos (by norm_num)))

lemma base_term (b j a : State N) :
    ‖dirac (1:Field N) b a * basis N a j‖ ≤
      (500 * exp rate * exp (-rate * dist (site b) (site j)) * exp 1) *
        exp (-1 * dist (site b) (site a)) := by
  by_cases h : dist (site b) (site a) ≤ 1
  · rw [norm_mul]
    have p := (SpectralRows.entryBound (dirac (1:Field N)) b a).trans (WilsonFree.upper N)
    have q := (localized a j).trans (mul_le_mul_of_nonneg_left
      (shift_decay (j:=j) h) (by norm_num))
    refine (mul_le_mul p q (norm_nonneg _) (by norm_num)).trans ?_
    rw [mul_assoc _ (exp 1),← Real.exp_add 1]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr
      (by linarith : 0 ≤ 1 + -1 * dist (site b) (site a))))
    exact le_of_eq (by ring)
  · rw [range_dirac _ b a (not_le.mp h),zero_mul,norm_zero]
    positivity

theorem base_decay (b j : State N) :
    ‖base N b j‖ ≤ outputCost * exp (-rate * dist (site b) (site j)) := by
  rw [base,mul_apply]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun a _ => base_term b j a).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (site_shell (by norm_num : (0:ℝ) < 1) b)
    (by positivity)).trans ?_
  unfold outputCost
  exact le_of_eq (by ring)

end LocalDet

#print axioms LocalDet.shift_decay
#print axioms LocalDet.outputCost_pos
#print axioms LocalDet.base_term
#print axioms LocalDet.base_decay

end FiveBox
end YMCS.Marked.FiniteLevel
