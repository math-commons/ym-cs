import RayAverage
/-!
# The deficit of normalized purity is exactly directional variance minus radial variance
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

open Variance
variable {w : X → ℝ}

def variation (μ : Measure X) (w : X → ℝ) :=
  ∫ v, spread μ w (K.direction w v) ∂μ.prod μ

theorem spread_ray (s : K.adj = K) (h : ∀ x, 0 < w x) (v : X × X) :
    spread μ w (K.direction w v) =
      (∫ x, w x ∂μ) * (∫ x, ‖K.ray x v‖^2 / w x ∂μ) -
        ‖(K.square μ).amplitude v.2 v.1‖^2 := by
  unfold direction
  rw [spread_div h (fun x => K.ray x v),K.ray_mean s]

lemma spread_cont (s : K.adj = K) (cw : Continuous w) (h : ∀ x, 0 < w x) :
    Continuous (fun v => spread μ w (K.direction w v)) := by
  simp_rw [K.spread_ray s h]
  exact (continuous_const.mul (K.density_average_cont cw h)).sub
    (((K.square μ).amplitude_cont.comp continuous_swap).norm.pow 2)

theorem variation_eq (s : K.adj = K) (cw : Continuous w) (h : ∀ x, 0 < w x) :
    K.variation μ w - radial μ w (K.diagonal μ) =
      (K.mass μ)^2 - (K.square μ).mass μ := by
  have a : Continuous (fun v => (∫ x, w x ∂μ) * (∫ x, ‖K.ray x v‖^2 / w x ∂μ)) :=
    continuous_const.mul (K.density_average_cont cw h)
  have b : Continuous (fun v : X × X => ‖(K.square μ).amplitude v.2 v.1‖^2) :=
    ((K.square μ).amplitude_cont.comp continuous_swap).norm.pow 2
  simp only [variation,K.spread_ray s h]
  rw [integral_sub (continuous_int a) (continuous_int b),integral_const_mul,
    K.ray_average cw h,Kernel.mass_amplitude,radial]
  unfold mass
  ring

theorem variation_bound (s : K.adj = K) (cw : Continuous w) (h : ∀ x, 0 < w x) :
    (K.mass μ)^2 - (K.square μ).mass μ ≤ K.variation μ w := by
  rw [← K.variation_eq s cw h]
  exact sub_le_self _ (radial_nn cw K.diag_cont h)

end Kernel

#print axioms Kernel.spread_ray
#print axioms Kernel.spread_cont
#print axioms Kernel.variation_eq
#print axioms Kernel.variation_bound

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
