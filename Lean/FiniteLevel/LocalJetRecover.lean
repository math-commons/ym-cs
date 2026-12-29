import LocalJetSpare
/-!
# Recovering the exact physical exponent from the degree-weighted variables
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet

open YMCS.Vertices YMCS.CountableRows YMCS.Occurrence MeasureTheory
open YMCS.Marked.Rows
variable {ι α E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
variable (V : Input ι α E ℂ) (P : Parameters) (s : Spare P)

def highOrder (m : α →₀ ℕ) : ℕ := m.sum fun a n => V.p a * n

def discount (v : α → ℂ) (a : α) : ℂ := (2:ℂ)⁻¹ ^ V.p a * v a

lemma discount_bound {v : α → ℂ} (b : ∀ a, ‖v a‖ ≤ 1) (a : α) :
    ‖discount V v a‖ ≤ 1 := by
  rw [discount,norm_mul,norm_pow,norm_inv,Complex.norm_ofNat]
  exact mul_le_one₀ (pow_le_one₀ (by norm_num) (by norm_num)) (norm_nonneg _) (b a)

lemma power_discount (v : α → ℂ) (m : α →₀ ℕ) :
    power (discount V v) m = (2:ℂ)⁻¹ ^ highOrder V m * power v m := by
  simp only [power,discount,highOrder,Finsupp.sum,Finsupp.prod,mul_pow,prod_mul_distrib,
    ← pow_mul,prod_pow_eq_pow_sum]

lemma discount_slot (v : α → ℂ) (a : α) (X : ι → E) :
    discount V v a * (boost V).term (half P s) X a =
    v a * V.term (twice P s) X a := by
  simp only [discount,boost,Input.term,Input.clip,half,twice,Complex.real_smul]
  have h (u c d : ℂ) (n : ℕ) : (2:ℂ)⁻¹ ^ n * u * (c * (2^n*d)) = u * (c*d) := by
    rw [inv_pow]
    field_simp
  exact h _ _ _ _

variable [LinearOrder ι] [Fintype ι] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem actual_discount (B : Finset ι) (v : α → ℂ) :
    actual (boost V) (half P s) μ B (discount V v) = actual V (twice P s) μ B v := by
  simp only [actual,discount_slot]
  rfl

#print axioms discount_bound
#print axioms power_discount
#print axioms discount_slot
#print axioms actual_discount

end YMCS.Curvature.Jet
