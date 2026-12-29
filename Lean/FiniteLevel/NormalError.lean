import NormalPolynomial
/-!
# Comparison of an analytic density on a real cut with its contracted evaluation
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Normal

open MeasureTheory
variable {ι : Type*} [Fintype ι] {b : ι → ℂ}


def mean (b : ι → ℂ) (f : (ι → ℝ) → ℂ) :=
  (∫ x, f x * weight b x) / denom b

lemma constant (b : ι → ℂ) (h : ∀ i, 0 < (b i).re) (z : ℂ) :
    mean b (fun _ => z) = z := by
  rw [mean,integral_const_mul,← denom,mul_div_cancel_right₀ _ (denom_ne h)]

lemma polynomial (h : ∀ i, 0 < (b i).re) (P : Test ι) :
    mean b (fun x => P.eval (place 1 x)) =
      mean 1 (fun x => P.eval (place (scale b) x)) := by
  rw [mean,mean,P.push h,denom_ratio h,mul_div_mul_left _ _ (factor_ne h)]

lemma compare {f g : (ι → ℝ) → ℂ} {L : (ι → ℝ) → ℝ}
    (hf : Integrable (fun x => f x * weight b x))
    (hg : Integrable (fun x => g x * weight b x))
    (hl : Integrable L) (he : ∀ x, ‖f x - g x‖ * ‖weight b x‖ ≤ L x) :
    ‖mean b f - mean b g‖ ≤ (∫ x, L x) / ‖denom b‖ := by
  rw [mean,mean,← sub_div,norm_div,← integral_sub hf hg]
  refine div_le_div_of_nonneg_right (norm_integral_le_of_norm_le hl
    (Filter.Eventually.of_forall fun x => ?_)) (norm_nonneg _)
  simpa [← sub_mul,norm_mul] using he x

theorem error (h : ∀ i, 0 < (b i).re) (P : Test ι)
    {f g : (ι → ℝ) → ℂ} {L R : (ι → ℝ) → ℝ}
    (hf : Integrable (fun x => f x * weight b x))
    (hg : Integrable (fun x => g x * weight 1 x))
    (hl : Integrable L) (hr : Integrable R)
    (e : ∀ x, ‖f x - P.eval (place 1 x)‖ * ‖weight b x‖ ≤ L x)
    (d : ∀ x, ‖P.eval (place (scale b) x) - g x‖ * ‖weight 1 x‖ ≤ R x) :
    ‖mean b f - mean 1 g‖ ≤
    (∫ x, L x) / ‖denom b‖ + (∫ x, R x) / ‖denom (1 : ι → ℂ)‖ := by
  have u := compare hf (P.integrable h 1) hl e
  rw [polynomial h] at u
  have v := compare (P.integrable (b := 1) (fun _ => one) (scale b)) hg hr d
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add u v)

#print axioms constant
#print axioms polynomial
#print axioms compare
#print axioms error

end YMCS.Normal
