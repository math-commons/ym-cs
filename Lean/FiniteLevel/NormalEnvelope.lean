import NormalError
/-!
# The real Gaussian price for the tails and the Taylor remainder
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Normal

open MeasureTheory
variable {ι : Type*} [Fintype ι] {b : ι → ℂ}


open Real
def bell (r : ℝ) (x : ι → ℝ) := ∏ i, exp (-r * x i ^ 2)

lemma bell_pos (r : ℝ) (x : ι → ℝ) : 0 < bell r x :=
  prod_pos fun _ _ => exp_pos _

lemma bell_int {r : ℝ} (h : 0 < r) :
    Integrable (bell r : (ι → ℝ) → ℝ) :=
  Integrable.fintype_prod (f := fun _ (t : ℝ) => exp (-r*t^2))
    (μ := fun _ => volume) (fun _ => integrable_exp_neg_mul_sq h)

lemma bell_mass (r : ℝ) :
    (∫ x : ι → ℝ, bell r x) = (√(π/r)) ^ Fintype.card ι := by
  unfold bell
  rw [integral_fintype_prod_volume_eq_prod
    (fun (_ : ι) (t : ℝ) => exp (-r*t^2))]
  simp only [integral_gaussian,prod_const,card_univ]

lemma weight_abs (h : ∀ i, (b i).re = 1) (x : ι → ℝ) :
    ‖weight b x‖ = bell 1 x := by
  simp only [weight,norm_prod,kernel,norm_cexp_neg_mul_sq,h,bell]

lemma mass_abs {c : ℂ} (h : 0 < c.re) : ‖mass c‖ = √(π/‖c‖) := by
  have z := congrArg norm (mass_sq h)
  rw [norm_pow,norm_div, Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos] at z
  rw [← z,sqrt_sq (norm_nonneg _)]

theorem total :
    (∫ x : ι → ℝ, bell 1 x) = ‖denom (1 : ι → ℂ)‖ := by
  simp [denom_eq,bell_mass,mass_abs one]

theorem price_half (h : ∀ i, 0 < (b i).re) :
    (∫ x : ι → ℝ, bell (1/2) x) / ‖denom b‖ = ∏ i, √(2 * ‖b i‖) := by
  rw [denom_eq,norm_prod,bell_mass,← card_univ,← prod_const, ← prod_div_distrib]
  apply prod_congr rfl
  intro i _
  rw [mass_abs (h i),← Real.sqrt_div (by positivity)]
  have p := norm_pos_iff.mpr (nonzero (h i))
  congr 1
  field_simp

lemma price_top (h : ∀ i, 0 < (b i).re) {K : ℝ} (u : ∀ i, ‖b i‖ ≤ K) :
    (∫ x : ι → ℝ, bell (1/2) x) / ‖denom b‖ ≤ (√(2*K)) ^ Fintype.card ι := by
  rw [price_half h, ← card_univ,← prod_const]
  exact prod_le_prod (fun _ _ => sqrt_nonneg _) fun i _ =>
    sqrt_le_sqrt (mul_le_mul_of_nonneg_left (u i) (by norm_num))

#print axioms bell_int
#print axioms weight_abs
#print axioms total
#print axioms price_half
#print axioms price_top

end YMCS.Normal
