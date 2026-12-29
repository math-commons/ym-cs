import NormalScale
/-!
# Real-variable Gaussian comparison in any finite number of diagonal modes
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Normal

open MeasureTheory
variable {ι : Type*} [Fintype ι] {b : ι → ℂ}


def weight (b : ι → ℂ) (x : ι → ℝ) : ℂ := ∏ i, kernel (b i) (x i)

def place (a : ι → ℂ) (x : ι → ℝ) (i : ι) := a i * x i

def scale (b : ι → ℂ) (i : ι) := tiltScale (b i)
def factor (b : ι → ℂ) := ∏ i, scale b i

def term (k : ι → ℕ) (x : ι → ℂ) := ∏ i, x i ^ k i

lemma monomial (b a : ι → ℂ) (k : ι → ℕ) (x : ι → ℝ) :
    term k (place a x) * weight b x =
      ∏ i, a i ^ k i * ((x i:ℂ)^k i * kernel (b i) (x i)) := by
  simp only [term, place, weight, mul_pow, prod_mul_distrib, mul_assoc]

lemma term_integrable (h : ∀ i, 0 < (b i).re) (a : ι → ℂ) (k : ι → ℕ) :
    Integrable (fun x => term k (place a x) * weight b x) := by
  simp_rw [monomial]
  exact Integrable.fintype_prod (f := fun i (t : ℝ) => a i ^ k i * ((t:ℂ)^k i *
    kernel (b i) t)) (μ := fun _ => volume) (fun i => (gauss_int (h i) (k i)).const_mul _)

lemma term_integral (b a : ι → ℂ) (k : ι → ℕ) :
    (∫ x, term k (place a x) * weight b x) = ∏ i, a i ^ k i * moment (b i) (k i) := by
  simp_rw [monomial]
  rw [integral_fintype_prod_volume_eq_prod (fun i (t : ℝ) => a i ^ k i *
    ((t:ℂ)^k i * kernel (b i) t))]
  simp only [integral_const_mul,moment]

theorem change (h : ∀ i, 0 < (b i).re) (k : ι → ℕ) :
    (∫ x, term k (place 1 x) * weight b x) =
      factor b * ∫ x, term k (place (scale b) x) * weight 1 x := by
  rw [term_integral,term_integral,factor,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only [Pi.one_apply, one_pow, one_mul, transform (h i), scale,mul_assoc]

lemma factor_ne (h : ∀ i, 0 < (b i).re) : factor b ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => scale_ne (h i)

theorem place_bound (h : ∀ i, 1 ≤ (b i).re) (x : ι → ℝ) :
    ‖place (scale b) x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [place,norm_mul, Complex.norm_real]
  exact (mul_le_of_le_one_left (norm_nonneg _) (scale_le (h i))).trans (norm_le_pi_norm x i)

#print axioms term_integrable
#print axioms change
#print axioms factor_ne
#print axioms place_bound

end YMCS.Normal
