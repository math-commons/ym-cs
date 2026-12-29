import ContourGuard
/-!
# Integrating the two real errors before dividing by signed quantities
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Contour

open MeasureTheory Real
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {p c : ℝ}

namespace Guard
variable (u : Guard X Y) (w : X → ℂ) [SFinite μ] [IsProbabilityMeasure ν]

theorem payment (hf : MeasurableSet u.fail)
    (hw : Integrable w μ) (hp : Integrable (u.peak w) μ)
    (hi : Integrable (u.charge w) (μ.prod ν)) :
    (∫ z, u.charge w z ∂μ.prod ν) =
     (∫ x, u.peak w x ∂μ) + ν.real u.fail * (∫ x, ‖w x‖ ∂μ) := by
  have eq (x : X) : (∫ y, u.charge w (x,y) ∂ν) =
      u.peak w x + ν.real u.fail * ‖w x‖ := by
    simp only [charge]
    rw [integral_add (integrable_const (μ:=ν) (u.peak w x)) ((integrable_const (μ:=ν) ‖w x‖).indicator hf),
      integral_indicator hf, setIntegral_const, integral_const,probReal_univ,one_smul,smul_eq_mul]
  rw [integral_prod _ hi]
  simp_rw [eq]
  rw [integral_add hp (hw.norm.const_mul _),integral_const_mul]

theorem both (hf : MeasurableSet u.fail)
    (hw : Integrable w μ) (hp : Integrable (u.peak w) μ)
    (hi : Integrable (u.charge w) (μ.prod ν))
    (a : Integrable (u.cap.indicator (base w)) (μ.prod ν))
    (b : Integrable (u.accept.indicator (base w)) (μ.prod ν))
    (peak_bound : (∫ x, u.peak w x ∂μ) ≤ p * (∫ x, ‖w x‖ ∂μ))
    (fail_bound : ν.real u.fail ≤ c) :
    let f := u.cap.indicator (base w)
    let g := u.accept.indicator (base w)
    let T := (p+c) * (∫ x, ‖w x‖ ∂μ)
    ‖(∫ z, f z ∂μ.prod ν) - (∫ z, g z ∂μ.prod ν)‖ ≤ T ∧
     (∫ z, ‖f z‖ ∂μ.prod ν) ≤ (∫ z, ‖g z‖ ∂μ.prod ν) + T := by
  apply joint a b hi (u.symmetric w)
  rw [u.payment w hf hw hp hi, add_mul]
  exact add_le_add peak_bound (mul_le_mul_of_nonneg_right fail_bound
    (integral_nonneg fun _ => norm_nonneg _))

end Guard

#print axioms Guard.payment
#print axioms Guard.both

end YMCS.Contour
