import ContourAverage
/-!
# Absolute comparison from a positive ball at every exceptional input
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

lemma ball_lower [IsFiniteMeasure ν]
    {g : Y → ℝ} (hg : Integrable g ν) (pos : ∀ y, 0 ≤ g y)
    {B : Set Y} (m : MeasurableSet B) (mass : p ≤ ν.real B)
    (hc : 0 ≤ c) (low : ∀ y ∈ B, c ≤ g y) :
    p*c ≤ ∫ y, g y ∂ν := by
  refine (mul_le_mul_of_nonneg_right mass hc).trans ?_
  rw [← smul_eq_mul, ← setIntegral_const]
  exact (setIntegral_mono_on (integrable_const _).integrableOn hg.integrableOn m low).trans
    (setIntegral_le_integral hg (Filter.Eventually.of_forall pos))

/-- Different points y may have unrelated replacement balls. -/
def Replacement (ν : Measure Y) (g f : Y → ℝ) (p c : ℝ) :=
  ∀ y, 0 < f y → ∃ B : Set Y, MeasurableSet B ∧ p ≤ ν.real B ∧
    ∀ z ∈ B, c * f y ≤ g z

theorem Replacement.point [IsFiniteMeasure ν] {g f : Y → ℝ}
    (h : Replacement ν g f p c) (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hg : Integrable g ν) (pos : ∀ y, 0 ≤ g y) (y : Y) :
    p*c*f y ≤ ∫ z, g z ∂ν := by
  by_cases e : 0 < f y
  · obtain ⟨B,m,mass,t⟩ := h y e
    rw [mul_assoc]
    exact ball_lower hg pos m mass (mul_nonneg hc e.le) t
  exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp hc) (not_lt.mp e)).trans
    (integral_nonneg pos)

theorem Replacement.mass [IsProbabilityMeasure ν] {g f : Y → ℝ}
    (h : Replacement ν g f p c) (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hg : Integrable g ν) (pos : ∀ y, 0 ≤ g y) (hf : Integrable f ν) :
    p*c * (∫ z, f z ∂ν) ≤ ∫ z, g z ∂ν := by
  have e := integral_mono (hf.const_mul (p*c)) (integrable_const (μ:=ν) (∫ z, g z ∂ν))
    (h.point hp hc hg pos)
  simpa only [integral_const_mul, integral_const,probReal_univ,one_smul] using e

#print axioms ball_lower
#print axioms Replacement.point
#print axioms Replacement.mass

end YMCS.Contour
