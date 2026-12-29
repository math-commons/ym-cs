import LoopStepBundleChain
/-!
# Gram rows with a signed summable crossing error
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

namespace Bundle
open scoped Matrix.Norms.L2Operator
open Real

variable {ι κ : Type*} [Fintype κ]

def gram (f : ι → κ → ℝ) (i j : ι) := ∑ a, f i a * f j a

lemma square_sum (f : ι → κ → ℝ) (S : Finset ι) :
    ∑ i ∈ S, ∑ j ∈ S, gram f i j = ∑ a, (∑ i ∈ S, f i a)^2 := by
  have h (i : ι) : ∑ j ∈ S, ∑ a, f i a * f j a = ∑ a, ∑ j ∈ S, f i a * f j a := sum_comm
  simp_rw [gram,h]
  rw [sum_comm]
  exact sum_congr rfl (fun a _ => by rw [sq,Finset.sum_mul]; simp only [Finset.mul_sum])

def ledger (q : ι → ι → ℝ) (U : Finset ι) (i : ι) := ∑ j ∈ U, q i j

def crossing (q : ι → ι → ℝ) (U S : Finset ι) :=
  ∑ i ∈ S, ∑ j ∈ U \ S, |q i j|

lemma lower (f : ι → κ → ℝ) {U S : Finset ι} (u : S ⊆ U) :
    -crossing (gram f) U S ≤ ∑ i ∈ S, ledger (gram f) U i := by
  have a : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, gram f i j := by
    rw [square_sum]; positivity
  have b : -crossing (gram f) U S ≤ ∑ i ∈ S, ∑ j ∈ U \ S, gram f i j := by
    unfold crossing
    rw [← Finset.sum_neg_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact sum_le_sum (fun j _ => neg_abs_le _)
  refine b.trans ((le_add_of_nonneg_right a).trans_eq ?_)
  rw [← Finset.sum_add_distrib]
  exact sum_congr rfl (fun i _ => sum_sdiff u)

end Bundle
end Step

#print axioms Step.Bundle.square_sum
#print axioms Step.Bundle.lower

end YMCS.Torus.WilsonLoop.Time
