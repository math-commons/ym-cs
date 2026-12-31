import ParityOddLine
import CurlMoment

/-!
# Realize the centered odd multiplier in the existing Maxwell noise space

A variation of the 0 curl by an averaged 0 potential pairs with the
1 curl through the negative centered time derivative. The variation is
orthogonal to every 0 curl. We only use this representative in the
specified two-point contraction.
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Odd
open Fourier
variable {N n : ℕ}

def variation (N i j k : ℕ) : Row :=
  ![avg N i * filterAt N j * filterAt N k,0,0]

lemma symbol_zero (N i j k : ℕ) : symbol rowX variation N i j k = 0 := by
  simp [symbol,gram,rowX,variation,Fin.sum_univ_three]

theorem cov_zero (N n : ℕ) : cov rowX variation N n = 0 := by
  simp [cov,transform3,symbol_zero]

lemma odd_symbol (N i j k : ℕ) :
    symbol variation rowY N i j k =
      (-(centered N k) * filterAt N i * filterAt N j * filterAt N k) /
        (denom N i j k:ℂ) := by
  rw [symbol, ← centered_conj, ← avg_sq N i]
  simp [gram,variation,rowY,Fin.sum_univ_three,centered]
  ring

lemma difference (p : 0 < n) (N k : ℕ) :
    (phase N k ^ n * (-centered N k)).re = (wave N k (n-1) - wave N k (n+1)) / 2 := by
  have t : phase N k ^ n * (-centered N k) =
      (phase N k ^ (n-1) - phase N k ^ (n+1)) / 2 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    rw [Nat.succ_eq_add_one,Nat.add_sub_cancel, centered_eq,pow_succ _ (i+1),pow_succ]
    linear_combination phase N k^i * unit N k / 2
  rw [t,wave_pow,wave_pow]
  simp [div_eq_mul_inv]

lemma summand (p : 0 < n) (N i j k : ℕ) :
    (phase N k ^ n * symbol variation rowY N i j k).re =
      filterAt N i * filterAt N j *
        ((wave N k (n-1) - wave N k (n+1)) * filterAt N k /
          (omega N i + omega N j + omega N k)) / 2 := by
  rw [odd_symbol,← mul_div_assoc,← mul_assoc,← mul_assoc,← mul_assoc,Complex.div_ofReal_re,
    Complex.mul_re,Complex.mul_re,Complex.mul_re,difference p,denom]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  ring

theorem kernel_cov (p : 0 < n) (N : ℕ) :
    kernel N n = (n:ℝ)^2 * (cov variation rowY N n).re := by
  unfold cov transform3 kernel box
  rw [sum_product,show (N:ℂ)^3 = (((N:ℝ)^3:ℝ):ℂ) by push_cast; rfl,Complex.div_ofReal_re]
  simp only [Complex.re_sum, summand p, ← sum_div, ← mul_sum]
  simp only [slice, as_sum, ← sum_div, ← mul_div_assoc]
  ring

#print axioms cov_zero
#print axioms odd_symbol
#print axioms kernel_cov
end YMCS.Marked.FiniteLevel.MixedUV.Axial.Odd
end
