import WallWeight
/-!
# Integrating the column second moment and its squared mean in the opposite order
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

def direction (w : X → ℝ) (v : X × X) (x : X) := K.ray x v / (w x : ℂ)

omit [MeasurableSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem direction_cont (cw : Continuous w) (h : ∀ x, 0 < w x) :
    Continuous (Function.uncurry (K.direction w)) :=
  (K.ray_cont.comp continuous_swap).div
    (Complex.continuous_ofReal.comp (cw.comp continuous_snd))
    (fun p => Complex.ofReal_ne_zero.mpr (h p.2).ne')

lemma density_average_cont (cw : Continuous w) (h : ∀ x, 0 < w x) :
    Continuous (fun v => ∫ x, ‖K.ray x v‖^2 / w x ∂μ) := by
  apply integrate_cont
  exact ((K.ray_cont.comp continuous_swap).norm.pow 2).div (cw.comp continuous_snd)
    (fun p => (h p.2).ne')

omit [T2Space X] in
theorem ray_average (cw : Continuous w) (h : ∀ x, 0 < w x) :
    (∫ v, ∫ x, ‖K.ray x v‖^2 / w x ∂μ ∂μ.prod μ) =
      ∫ x, K.diagonal μ x ^ 2 / w x ∂μ := by
  have c : Continuous (fun p : (X × X) × X => ‖K.ray p.2 p.1‖^2 / w p.2) :=
    ((K.ray_cont.comp continuous_swap).norm.pow 2).div (cw.comp continuous_snd)
      (fun p => (h p.2).ne')
  rw [integral_integral_swap (continuous_int c)]
  simp only [integral_div,K.ray_size]

omit [T2Space X] in
theorem mass_amplitude :
    (∫ v, ‖K.amplitude v.2 v.1‖^2 ∂μ.prod μ) = K.mass μ := by
  rw [mass_prod]
  simp only [unit_size,amplitude]

end Kernel

#print axioms Kernel.direction_cont
#print axioms Kernel.density_average_cont
#print axioms Kernel.ray_average
#print axioms Kernel.mass_amplitude

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
