import JetScaleSum
import JetPairGevrey
/-!
# Price of a high-order tail in physical normalization

Write F for inverse coupling on the output grid, z = gd/4 and x = zF.
Each marked input has one factor F. Cancelling those factors before
summing retains a power of z for each further pair of high degrees.
-/
set_option autoImplicit false
noncomputable section
open Finset Real
namespace YMCS.Curvature.Scales
open Jet

def powerPrice (δ : ℝ) (N : ℕ) := (coefficient N / δ)^N

variable {F t x z K δ u c r W : ℝ}

lemma powerPrice_pos (h : 0 < δ) (N : ℕ) : 0 < powerPrice δ N :=
  pow_pos (div_pos (coefficient_pos _) h) _

lemma balance (f : F*t^2 = 1) (e : x = z*F) (p R n : ℕ) :
    F^p * x^(n+R) * t^(2*(p+R)) = z^R * x^n := by
  rw [pow_mul,pow_add x,pow_add (t^2),show x^R = z^R * F^R by rw [e,mul_pow]]
  calc
    _ = (F*t^2)^p * (F*t^2)^R * (z^R * x^n) := by simp only [mul_pow]; ring
    _ = _ := by simp only [f,one_pow,one_mul]

theorem payment (ht : 0 < t) (f : F*t^2 = 1) (e : x = z*F)
    (hd : 0 < δ) (h : δ ≤ u) (p R n : ℕ)
    (hw : 0 ≤ W) (hw' : W ≤ K * F^p * x^(n+R)) (hr : c*x ≤ r) :
    W * exp (-r) * (coefficient (2*(p+R)) / u * t)^(2*(p+R)) ≤
    K * powerPrice δ (2*(p+R)) * z^R * (x^n * exp (-(c*x))) := by
  have hu := hd.trans_le h
  have hb := coefficient_pos (2*(p+R))
  have a := pow_le_pow_left₀ (mul_nonneg (div_nonneg hb.le hu.le) ht.le)
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hb.le hd h) ht.le) (2*(p+R))
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hw' (exp_pos _).le) a (by positivity)
    (mul_nonneg (hw.trans hw') (exp_pos _).le)).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hr)) (hw.trans hw'))
    (by positivity : 0 ≤ (coefficient (2*(p+R)) / δ * t)^(2*(p+R)))).trans_eq ?_
  rw [mul_pow, powerPrice]
  calc
    _ = K * (coefficient (2*(p+R)) / δ)^(2*(p+R)) *
        (F^p * x^(n+R) * t^(2*(p+R))) * exp (-(c*x)) := by ring
    _ = _ := by rw [balance f e]; ring

theorem fin_scales {J : ℕ} {v : ℕ → ℝ} (h : Cascade J v) (hc : 0 < c) (n : ℕ) :
    (∑ i : Fin J, v i ^ (n+1) * exp (-(c*v i))) ≤ reserve c n := by
  simpa only [← Fin.sum_univ_eq_sum_range] using sum_scales h hc n

#print axioms payment
end YMCS.Curvature.Scales
end
