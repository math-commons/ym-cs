import NormalParts
/-!
# Normalized complex Gaussian modes act by a contraction on monomials
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Normal

open MeasureTheory
open scoped ComplexConjugate
variable {c : ℂ}


def tiltScale (c : ℂ) := mass c / mass 1

lemma one : 0 < (1:ℂ).re := by simp

lemma nonzero (h : 0 < c.re) : c ≠ 0 := by
  intro v
  simp [v] at h

lemma scale_sq (h : 0 < c.re) : c * tiltScale c ^ 2 = 1 := by
  rw [tiltScale,div_pow,mass_sq h,mass_sq one,div_one]
  have := nonzero h
  have a := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

lemma scale_le (h : 1 ≤ c.re) : ‖tiltScale c‖ ≤ 1 := by
  have hp : 0 < c.re := zero_lt_one.trans_le h
  have a := congrArg norm (scale_sq hp)
  rw [norm_mul,norm_pow,norm_one] at a
  have hc := h.trans (Complex.re_le_norm c)
  have t := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖tiltScale c‖)
  nlinarith only [a,t]

lemma scale_ne (h : 0 < c.re) : tiltScale c ≠ 0 :=
  div_ne_zero (mass_ne h) (mass_ne one)

theorem transform (h : 0 < c.re) (m : ℕ) :
    moment c m = tiltScale c * tiltScale c ^ m * moment 1 m := by
  induction m using Nat.twoStepInduction with
  | zero =>
    simp [tiltScale, ← show mass 1 = moment 1 0 by rfl,
      ← show mass c = moment c 0 by rfl, mass_ne one]
  | one => simp [mean_zero]
  | more m ih _ =>
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (nonzero h))
    rw [step h,ih, pow_add]
    calc
      _ = tiltScale c * tiltScale c ^ m * (2 * 1 * moment 1 (m+2)) := by
        rw [step one]
        ring
      _ = 2 * (c * tiltScale c ^ 2) *
            (tiltScale c * tiltScale c ^ m * moment 1 (m+2)) := by
        rw [scale_sq h]
        ring
      _ = _ := by ring

#print axioms scale_sq
#print axioms scale_le
#print axioms transform

end YMCS.Normal
