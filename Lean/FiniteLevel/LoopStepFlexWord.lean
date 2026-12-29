import LoopStepFlexReserve
/-!
# A uniform Gaussian price for any finite marked occurrence list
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
variable {η t δ ε X : ℝ} {ι : Type*}

theorem rem_budget (S : Finset ι) (a : ι → Occ t η δ ε) :
    ∑ i ∈ S, (a i).rem ≤ ∑ i ∈ S, (a i).j := by
  exact sum_le_sum fun i _ => Nat.sub_le .. 

theorem word (S : Finset ι) (a : ι → Occ t η δ ε) (h : ∀ i ∈ S, (a i).M ≤ X) :
    ∏ i ∈ S, (a i).left ≤ (∏ i ∈ S, (a i).cost)*(η/δ*X)^(∑ i ∈ S, (a i).rem) := by
  rw [← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  exact prod_le_prod (fun i _ => (a i).left_nn) (fun i hi => (a i).bound (h i hi))

theorem high (S : Finset ι) (a : ι → Occ t η δ ε)
    {D : ℕ} (r : η/δ ≤ reserve D) (u : 0 ≤ η/δ) (p : 1 ≤ X)
    (h : ∀ i ∈ S, (a i).M ≤ X) (q : ∑ i ∈ S, (a i).j ≤ D) :
    ∏ i ∈ S, (a i).left ≤ (∏ i ∈ S, (a i).cost)*Real.exp (X^2/8) :=
  (word S a h).trans (mul_le_mul_of_nonneg_left
    (reserve_power p u r ((rem_budget S a).trans q))
    (prod_nonneg fun i _ => (a i).cost_nn))

end Flex
end Step

#print axioms Step.Flex.rem_budget
#print axioms Step.Flex.word
#print axioms Step.Flex.high

end YMCS.Torus.WilsonLoop.Time
