import AtomicPin
/-!
# Weighted variances and the radial correction from a freely chosen positive weight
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

namespace Variance
variable [MeasurableSpace X] [CompactSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
def spread (μ : Measure X) (w : X → ℝ) (f : X → ℂ) :=
  (∫ x, w x ∂μ) * (∫ x, w x * ‖f x‖^2 ∂μ) - ‖∫ x, (w x : ℂ) * f x ∂μ‖^2

def radial (μ : Measure X) (w p : X → ℝ) :=
  (∫ x, w x ∂μ) * (∫ x, p x ^ 2 / w x ∂μ) - (∫ x, p x ∂μ)^2

variable {w p : X → ℝ}

lemma radial_nn (cw : Continuous w) (cp : Continuous p) (h : ∀ x, 0 < w x) :
    0 ≤ radial μ w p := by
  apply sub_nonneg.mpr
  apply quadratic
  apply quadratic_average cw cp ((cp.pow 2).div cw (fun x => (h x).ne'))
  intro x t
  have a := h x
  change 0 ≤ t*t*w x + 2*t*p x + p x ^ 2 / w x
  field_simp
  nlinarith [sq_nonneg (t * w x + p x)]

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ]

theorem spread_div (h : ∀ x, 0 < w x) (f : X → ℂ) :
    spread μ w (fun x => f x / (w x : ℂ)) =
      (∫ x, w x ∂μ) * (∫ x, ‖f x‖^2 / w x ∂μ) - ‖∫ x, f x ∂μ‖^2 := by
  have e (x) : w x * ‖f x / (w x : ℂ)‖^2 = ‖f x‖^2 / w x := by
    have a := h x
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos a]
    field_simp
  have d (x) : (w x : ℂ) * (f x / (w x : ℂ)) = f x :=
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (h x).ne')
  simp only [spread,e,d]

theorem radial_eq (h : ∀ x, 0 < w x) :
    spread μ w (fun x => (p x : ℂ) / (w x : ℂ)) = radial μ w p := by
  rw [spread_div h (fun x => (p x : ℂ)),radial,integral_complex_ofReal]
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]

end Variance

#print axioms Variance.radial_nn
#print axioms Variance.spread_div
#print axioms Variance.radial_eq

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
