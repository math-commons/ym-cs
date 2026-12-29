import ColourDecay
/-!
# Sum the decay bounds uniformly over all output rows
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

def total : ℝ := (2400 * price 4 tailRate 0) * (exp 1 * price 4 1 0)

lemma total_pos : 0 < total :=
  mul_pos (mul_pos (by norm_num) (price_pos tail_pos))
    (mul_pos (exp_pos _) (price_pos (by norm_num)))

theorem row_sum (j : State N) : ∑ i, rowPrice j i ≤ total := by
  unfold rowPrice total coef
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (site_shell tail_pos j) (by norm_num : (0:ℝ) ≤ 2400))
    (mul_nonneg (exp_pos 1).le (price_pos (by norm_num : (0:ℝ)<1)).le))
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun b _ => ?_
  rw [← mul_sum,← mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (site_shell (by norm_num : (0:ℝ)<1) b) (exp_pos _).le) (by positivity)

def tariff (K : ℝ) := 4*K^2 + 2*K

lemma tariff_nonneg {K : ℝ} (k : 0 ≤ K) : 0 ≤ tariff K := by unfold tariff; positivity

theorem tariff_sum (j : State N) :
    ∑ i, tariff (rowPrice j i) ≤ tariff total := by
  have a := row_sum j
  have b := sum_sq_le_sq_sum_of_nonneg (s:=univ) (fun i _ => row_nonneg j i)
  have c := sum_nonneg (s:=univ) (fun i _ => row_nonneg j i)
  unfold tariff
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (b.trans (pow_le_pow_left₀ c a 2))
    (by norm_num)) (mul_le_mul_of_nonneg_left a (by norm_num))

lemma norm_entry (i j : State N) : ‖base N i j‖ ≤ weight (base N) j := by
  have h : ‖base N i j‖^2 ≤ weight (base N) j :=
    single_le_sum (f:=fun b => ‖base N b j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  nlinarith [at_least j,sq_nonneg (‖base N i j‖ - 1)]

end LocalDet

#print axioms LocalDet.total_pos
#print axioms LocalDet.row_sum
#print axioms LocalDet.tariff_nonneg
#print axioms LocalDet.tariff_sum
#print axioms LocalDet.norm_entry

end FiveBox
end YMCS.Marked.FiniteLevel
