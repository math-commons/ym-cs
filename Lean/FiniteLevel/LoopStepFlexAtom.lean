import LoopStepFlexStrip
/-!
# One slot per marked occurrence pays an arbitrary small occurrence fee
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

variable {η t δ M ε : ℝ} {j p : ℕ}

lemma Cap.ordinary (c : Cap t η δ ε M) {r : ℕ} (h : r ≤ 2) (n : j ≤ p) :
    (η/t)^j * (t*M)^p * M^r ≤ δ^p * M^2 * (η/δ*M)^j := by
  rw [mul_right_comm (δ^p)]
  exact mul_le_mul (c.strip n) (pow_le_pow_right₀ c.lower h) (pow_nonneg c.nn _)
    (mul_nonneg (pow_nonneg c.delta.le _) (pow_nonneg
     (mul_nonneg (div_nonneg (c.pos.le.trans c.top) c.delta.le) c.nn) _))

lemma Cap.mark (c : Cap t η δ ε M) (h : 0 < p) (n : j ≤ p) :
    (η/t)^j * (t*M)^p ≤ δ^p * M^2 * ε * (η/δ*M)^(j-1) := by
  rcases j with _|j
  · rcases p with _|p
    · omega
    rw [pow_zero,one_mul,Nat.zero_sub,pow_zero,mul_one,pow_succ,pow_succ]
    have a := mul_le_mul (pow_le_pow_left₀ (mul_nonneg c.pos.le c.nn) c.upper p)
      c.paid (mul_nonneg c.pos.le c.nn) (pow_nonneg c.delta.le _)
    exact a.trans_eq (by ring)
  refine (c.strip n).trans ?_
  rw [pow_succ, Nat.add_sub_cancel]
  have a := mul_le_mul_of_nonneg_left c.shifted (pow_nonneg
    (mul_nonneg (div_nonneg (c.pos.le.trans c.top) c.delta.le) c.nn) j)
  exact (mul_le_mul_of_nonneg_left a (pow_nonneg c.delta.le p)).trans_eq (by ring)

end Flex
end Step

#print axioms Step.Flex.Cap.ordinary
#print axioms Step.Flex.Cap.mark

end YMCS.Torus.WilsonLoop.Time
