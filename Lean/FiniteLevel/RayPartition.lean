import RayCover
/-!
# Allocation of Haar mass to sectors permits soft overlapping selection
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

open scoped Matrix.Norms.Operator
attribute [local instance] mENorm
variable [MeasurableSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [IsFiniteMeasure μ]

namespace Kernel
variable (K : Kernel X Unit)

variable {ν : Measure X} [IsFiniteMeasure ν]
variable {I : Type} [Fintype I] (ξ : I → Measure X) [∀ i, IsFiniteMeasure (ξ i)]

omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
lemma pair_dominated (d : (∑ i, ξ i) ≤ μ) :
    (∑ i, (ξ i).prod (ξ i)) ≤ μ.prod μ := by
  apply le_trans _ (Measure.prod_mono d d)
  rw [← Measure.sum_fintype ξ,Measure.prod_sum,Measure.sum_fintype,Fintype.sum_prod_type]
  refine Finset.sum_le_sum (fun i _ => ?_)
  simpa only [Measure.sum_fintype] using Measure.le_sum (fun j => (ξ i).prod (ξ j)) i

theorem partition_bound (s : K.adj = K) (d : (∑ i, ξ i) = μ)
    {w : I → X → ℝ} (cw : ∀ i, Continuous (w i)) (p : ∀ i x, 0 < w i x)
    {v : ℝ} (hv : 0 ≤ v)
    (h : (∑ i, K.conditional μ (ξ i) (w i)) ≤
      (1-v) * ∑ i, (K.portion μ (ξ i))^2) :
    v * (K.mass μ)^2 ≤ Fintype.card I * (K.square μ).mass μ := by
  have c : 1 * K.mass μ ≤ ∑ i, K.portion μ (ξ i) := by rw [K.diagonal_portion ξ d,one_mul]
  simpa only [one_pow,mul_one] using K.covered ξ s
    (pair_dominated ξ d.le) cw p zero_le_one hv c h

end Kernel

#print axioms Kernel.pair_dominated
#print axioms Kernel.partition_bound

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
