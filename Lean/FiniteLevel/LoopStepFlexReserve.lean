import LoopStepFlexOccurrence
/-!
# Fixed Gaussian reserve for every stripped remainder degree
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

namespace Step
open Reference Vacuum.Forest

namespace Flex
variable {x a : ℝ} {n D : ℕ}

def reserve (D : ℕ) : ℝ := 1 / (8^D * D.factorial)

lemma reserve_pos (D : ℕ) : 0 < reserve D := by
  unfold reserve
  positivity

lemma reserve_le (D : ℕ) : reserve D ≤ 1 := by
  have h : (1:ℝ) ≤ D.factorial := by exact_mod_cast Nat.factorial_pos D
  exact one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) h) |>.trans (by norm_num)

lemma reserve_moment (D : ℕ) (p : 1 ≤ x) : reserve D * x^D ≤ Real.exp (x^2/8) := by
  have h := Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ x^2/8) D
  refine le_trans ?_ h
  have b : x ≤ x^2 := le_self_pow₀ p (by decide)
  have k : 0 ≤ x := by linarith
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ k b D) (reserve_pos D).le).trans_eq ?_
  rw [reserve,div_pow]
  ring

lemma reserve_power (p : 1 ≤ x) (h : 0 ≤ a) (r : a ≤ reserve D) (q : n ≤ D) :
    (a*x)^n ≤ Real.exp (x^2/8) := by
  by_cases w : n = 0
  · rw [w,pow_zero]
    exact Real.one_le_exp_iff.mpr (by positivity)
  have k : a^n ≤ a := pow_le_of_le_one h (r.trans (reserve_le D)) w
  rw [mul_pow]
  exact (mul_le_mul (k.trans r) (pow_le_pow_right₀ p q)
    (pow_nonneg (by linarith) _) (reserve_pos D).le).trans (reserve_moment D p)

end Flex
end Step

#print axioms Step.Flex.reserve_pos
#print axioms Step.Flex.reserve_le
#print axioms Step.Flex.reserve_moment
#print axioms Step.Flex.reserve_power

end YMCS.Torus.WilsonLoop.Time
