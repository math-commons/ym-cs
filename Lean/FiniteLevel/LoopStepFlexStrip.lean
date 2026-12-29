import LoopStepNearScale
/-!
# Stripped powers at a high site with a clipped Gaussian radius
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

structure Cap (t η δ ε M : ℝ) : Prop where
  pos : 0 < t
  top : t ≤ η
  delta : 0 < δ
  eps : 0 < ε
  small : η ≤ ε*δ
  lower : 1 ≤ M
  upper : t*M ≤ δ

lemma Cap.nn (c : Cap t η δ ε M) : 0 ≤ M := zero_le_one.trans c.lower

lemma Cap.paid (c : Cap t η δ ε M) : t * M ≤ δ * ε * M^2 := by
  have b := mul_le_mul_of_nonneg_right (c.top.trans c.small) c.nn
  rw [mul_comm ε] at b
  exact b.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ c.lower (by decide))
    (mul_nonneg c.delta.le c.eps.le))

lemma Cap.shifted (c : Cap t η δ ε M) : η/δ*M ≤ ε * M^2 := by
  have b := mul_le_mul_of_nonneg_right ((div_le_iff₀ c.delta).mpr c.small) c.nn
  exact b.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ c.lower (by decide)) c.eps.le)

lemma Cap.strip (c : Cap t η δ ε M) (n : j ≤ p) :
    (η/t)^j * (t*M)^p ≤ δ^p * (η/δ*M)^j := by
  have eq : (η/t)^j * (t*M)^p =
       (η*M)^j * (t*M)^(p-j) := by
    conv => lhs; rhs; rw [← Nat.add_sub_of_le n,pow_add]
    rw [← mul_assoc,← mul_pow,← mul_assoc,div_mul_cancel₀ _ c.pos.ne']
  have eq' : δ^p * (η/δ*M)^j = (η*M)^j * δ^(p-j) := by
    conv => lhs; lhs; rw [← Nat.add_sub_of_le n,pow_add]
    rw [mul_right_comm,← mul_pow,← mul_assoc,mul_div_cancel₀ _ c.delta.ne']
  rw [eq,eq']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg c.pos.le c.nn) c.upper _) (pow_nonneg (mul_nonneg (c.pos.le.trans c.top) c.nn) _)

end Flex
end Step

#print axioms Step.Flex.Cap.nn
#print axioms Step.Flex.Cap.paid
#print axioms Step.Flex.Cap.shifted
#print axioms Step.Flex.Cap.strip

end YMCS.Torus.WilsonLoop.Time
