import RayRotate
/-!
# A conditional variance identity on any part of the spin-resolved cut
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
open Variance
variable {w : X → ℝ}

def portion (μ ν : Measure X) := ∫ x, K.diagonal μ x ∂ν

def conditional (μ ν : Measure X) (w : X → ℝ) :=
  ∫ v, spread ν w (K.direction w v) ∂μ.prod μ

omit [T2Space X] in
theorem mixed_average (cw : Continuous w) (h : ∀ x, 0 < w x) :
    (∫ v, ∫ x, ‖K.ray x v‖^2 / w x ∂ν ∂μ.prod μ) =
      ∫ x, K.diagonal μ x ^ 2 / w x ∂ν := by
  have c : Continuous (fun p : (X × X) × X => ‖K.ray p.2 p.1‖^2 / w p.2) :=
    ((K.ray_cont.comp continuous_swap).norm.pow 2).div (cw.comp continuous_snd)
      (fun p => (h p.2).ne')
  rw [integral_integral_swap (continuous_int c)]
  simp only [integral_div,K.ray_size]

theorem conditional_eq (s : K.adj = K) (cw : Continuous w) (h : ∀ x, 0 < w x) :
    K.conditional μ ν w - radial ν w (K.diagonal μ) =
      (K.portion μ ν)^2 - (K.square μ).mass ν := by
  have a : Continuous (fun v => (∫ x, w x ∂ν) * (∫ x, ‖K.ray x v‖^2 / w x ∂ν)) :=
    continuous_const.mul (K.density_average_cont cw h)
  have b : Continuous (fun v : X × X => ‖(K.square ν).amplitude v.2 v.1‖^2) :=
    ((K.square ν).amplitude_cont.comp continuous_swap).norm.pow 2
  simp only [conditional,K.spread_ray s h]
  rw [integral_sub (continuous_int a) (continuous_int b),integral_const_mul,
    K.mixed_average cw h,Kernel.mass_amplitude,K.alternating s,radial,portion]
  ring

theorem conditional_bound (s : K.adj = K) (cw : Continuous w) (h : ∀ x, 0 < w x) :
    (K.portion μ ν)^2 - (K.square μ).mass ν ≤ K.conditional μ ν w := by
  rw [← K.conditional_eq s cw h]
  exact sub_le_self _ (radial_nn cw K.diag_cont h)

end Kernel

#print axioms Kernel.mixed_average
#print axioms Kernel.conditional_eq
#print axioms Kernel.conditional_bound

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
