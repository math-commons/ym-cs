import RayPieces
/-!
# A square-summed conditional budget pays for one finite family of low modes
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

lemma squares (f : I → ℝ) : (∑ i, f i)^2 ≤ Fintype.card I * ∑ i, f i^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) f

lemma diagonal_portion (u : (∑ i, ξ i) = μ) :
    (∑ i, K.portion μ (ξ i)) = K.mass μ := by
  unfold mass portion
  symm
  exact (congrArg (fun ν => ∫ x, K.diagonal μ x ∂ν) u.symm).trans
    (integral_finsetSum_measure (fun i _ => continuous_int K.diag_cont))

theorem covered (s : K.adj = K) (d : (∑ i, (ξ i).prod (ξ i)) ≤ μ.prod μ)
    {w : I → X → ℝ} (cw : ∀ i, Continuous (w i)) (p : ∀ i x, 0 < w i x)
    {v a : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v)
    (cover : a * K.mass μ ≤ ∑ i, K.portion μ (ξ i))
    (h : (∑ i, K.conditional μ (ξ i) (w i)) ≤
      (1-v) * ∑ i, (K.portion μ (ξ i))^2) :
    (v*a^2) * (K.mass μ)^2 ≤ Fintype.card I * (K.square μ).mass μ := by
  have u := K.sum_gain ξ s d cw p
  rw [Finset.sum_sub_distrib] at u
  have q : v * (∑ i, (K.portion μ (ξ i))^2) ≤ (K.square μ).mass μ := by
    linarith only [h,u]
  have r := mul_le_mul_of_nonneg_left ((pow_le_pow_left₀
    (mul_nonneg ha K.mass_nn) cover 2).trans (squares _)) hv
  linarith only [r,mul_le_mul_of_nonneg_left q (show (0:ℝ) ≤ Fintype.card I by positivity)]

end Kernel

#print axioms Kernel.squares
#print axioms Kernel.diagonal_portion
#print axioms Kernel.covered

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
