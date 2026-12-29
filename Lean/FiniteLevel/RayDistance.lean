import PinOverlap
/-!
# The directional change under a block update can be read off one time-doubled kernel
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

open Jump

lemma scalar_pair (A B : Mat Unit) :
    dot A B = realPair (A () ()) (B () ()) := by
  rw [dot_symm]
  simp only [dot,trace,diag_apply,Matrix.mul_apply,Fintype.sum_unique,
    conjTranspose_apply,Complex.star_def,realPair,mul_comm]

theorem ray_overlap (x y : X) :
    (∫ v, realPair (K.ray x v) (K.ray y v) ∂μ.prod μ) =
      size ((K.square μ).run y x) := by
  rw [← K.pin_overlap,pair_prod]
  simp only [scalar_pair,ray,amplitude]

lemma div_pair (a b : ℂ) (r s : ℝ) :
    realPair (a/(r:ℂ)) (b/(s:ℂ)) = realPair a b / (r*s) := by
  rw [realPair,map_div₀,Complex.conj_ofReal,div_mul_div_comm,← Complex.ofReal_mul,
    Complex.div_ofReal_re,realPair]

def displacement (μ : Measure X) [IsFiniteMeasure μ] (w : X → ℝ) (x y : X) :=
  (K.diagonal μ x / w x)^2 + (K.diagonal μ y / w y)^2 -
    2 * (size ((K.square μ).run y x) / (w x * w y))

theorem displacement_eq (w : X → ℝ) (x y : X) :
    (∫ v, ‖K.direction w v x - K.direction w v y‖^2 ∂μ.prod μ) =
      K.displacement μ w x y := by
  have c (z : X) : Continuous (fun v => K.ray z v) :=
    K.ray_cont.comp (continuous_const.prodMk continuous_id)
  have d (z : X) : Continuous (fun v => K.direction w v z) := (c z).div_const _
  have h (z : X) : Integrable (fun v => ‖K.direction w v z‖^2) (μ.prod μ) :=
    continuous_int ((d z).norm.pow 2)
  have p : Integrable (fun v => ‖K.direction w v x‖^2 + ‖K.direction w v y‖^2) (μ.prod μ) :=
    (h x).add (h y)
  have q : Integrable (fun v => 2 * realPair (K.direction w v x) (K.direction w v y))
      (μ.prod μ) := continuous_int (continuous_const.mul (pair_cont (d x) (d y)))
  simp only [difference]
  rw [integral_sub p q,integral_add (h x) (h y),integral_const_mul]
  simp only [direction,norm_div,Complex.norm_real,Real.norm_eq_abs,div_pow,sq_abs,div_pair,
    integral_div,K.ray_size,K.ray_overlap,displacement]

end Kernel

#print axioms Kernel.scalar_pair
#print axioms Kernel.ray_overlap
#print axioms Kernel.div_pair
#print axioms Kernel.displacement_eq

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
