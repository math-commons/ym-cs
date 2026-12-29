import NormalProduct
/-!
# An exact polynomial calculation before bounding analytic remainders
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Normal

open MeasureTheory
variable {ι : Type*} [Fintype ι] {b : ι → ℂ}


structure Test (ι : Type*) where
  support : Finset (ι → ℕ)
  coeff : (ι → ℕ) → ℂ

namespace Test
variable (P : Test ι)

def eval (x : ι → ℂ) := ∑ k ∈ P.support, P.coeff k * term k x

theorem integrable (h : ∀ i, 0 < (b i).re) (a : ι → ℂ) :
    Integrable (fun x => P.eval (place a x) * weight b x) := by
  simp only [eval,sum_mul,mul_assoc]
  exact integrable_finsetSum _ (fun k _ => (term_integrable h a k).const_mul _)

theorem integral (h : ∀ i, 0 < (b i).re) (a : ι → ℂ) :
    (∫ x, P.eval (place a x) * weight b x) =
      ∑ k ∈ P.support, P.coeff k * (∫ x, term k (place a x) * weight b x) := by
  simp only [eval,sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun k _ => (term_integrable h a k).const_mul _)]
  simp only [integral_const_mul]

theorem push (h : ∀ i, 0 < (b i).re) :
    (∫ x, P.eval (place 1 x) * weight b x) =
      factor b * ∫ x, P.eval (place (scale b) x) * weight 1 x := by
  rw [P.integral h,P.integral (b := 1) (fun _ => one), mul_sum]
  apply sum_congr rfl
  intro k _
  rw [change h]
  ring

end Test

theorem weight_int (h : ∀ i, 0 < (b i).re) : Integrable (weight b) :=
  Integrable.fintype_prod (f := fun i (t : ℝ) => kernel (b i) t)
    (μ := fun _ => volume) (fun i => integrable_cexp_neg_mul_sq (h i))

def denom (b : ι → ℂ) := ∫ x, weight b x

lemma denom_eq (b : ι → ℂ) : denom b = ∏ i, mass (b i) := by
  rw [denom]
  unfold weight
  rw [integral_fintype_prod_volume_eq_prod (fun i (t : ℝ) => kernel (b i) t)]
  simp [mass,moment]

lemma denom_ne (h : ∀ i, 0 < (b i).re) : denom b ≠ 0 := by
  rw [denom_eq]
  exact prod_ne_zero_iff.mpr fun i _ => mass_ne (h i)

theorem denom_ratio (h : ∀ i, 0 < (b i).re) :
    denom b = factor b * denom (1 : ι → ℂ) := by
  simpa [term,denom] using change h (0 : ι → ℕ)

#print axioms Test.push
#print axioms denom_ne
#print axioms denom_ratio

end YMCS.Normal
