import RayRegion
/-!
# Sum the conditional gains without any comparison between different pieces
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

omit [T2Space X] in
theorem sum_mass (d : (∑ i, (ξ i).prod (ξ i)) ≤ μ.prod μ) :
    (∑ i, K.mass (ξ i)) ≤ K.mass μ := by
  have c : Continuous (fun z : X × X => size (K.run z.2 z.1)) :=
    size_cont.comp (K.smooth continuous_snd continuous_fst)
  have t := integral_mono_measure d (Eventually.of_forall fun z => size_nn _)
    (continuous_int c)
  rw [integral_finsetSum_measure (fun i _ => continuous_int c)] at t
  simp only [mass_prod]
  exact t

theorem sum_gain (s : K.adj = K) (d : (∑ i, (ξ i).prod (ξ i)) ≤ μ.prod μ)
    {w : I → X → ℝ} (cw : ∀ i, Continuous (w i)) (p : ∀ i x, 0 < w i x) :
    (∑ i, ((K.portion μ (ξ i))^2 - K.conditional μ (ξ i) (w i))) ≤ (K.square μ).mass μ := by
  apply le_trans _ ((K.square μ).sum_mass ξ d)
  apply Finset.sum_le_sum
  intro i _
  linarith only [K.conditional_bound (μ:=μ) (ν:=ξ i) s (cw i) (p i)]

theorem one_piece (s : K.adj = K) (d : ν ≤ μ)
    {w : X → ℝ} (cw : Continuous w) (p : ∀ x, 0 < w x)
    {v a : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v)
    (cover : a * K.mass μ ≤ K.portion μ ν)
    (h : K.conditional μ ν w ≤ (1-v) * (K.portion μ ν)^2) :
    (v*a^2) * (K.mass μ)^2 ≤ (K.square μ).mass μ := by
  have u := K.conditional_bound (ν:=ν) (μ:=μ) s cw p
  have r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg ha K.mass_nn) cover 2) hv
  have t := (K.square μ).sum_mass (fun _ : Unit => ν) (by
    simpa using Measure.prod_mono d d)
  rw [Fintype.sum_unique] at t
  linarith only [u,r,h,t]

end Kernel

#print axioms Kernel.sum_mass
#print axioms Kernel.sum_gain
#print axioms Kernel.one_piece

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
