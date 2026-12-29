import CurlWave
/-!
# Real wave recurrence, periodic reversal and contact support
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open FiveBox
open FiveBox.Momentum (angle)
variable {N n i j m k : ℕ} {s : ℝ}

lemma wave_pow (N k n : ℕ) : wave N k n = ((phase N k)^n).re := by
  rw [wave,mul_comm,Momentum.multiple]
  rfl

lemma wave_one (N k : ℕ) : wave N k 1 = 1-omega N k/2 := by
  rw [wave_pow,pow_one,phase_re]

lemma phase_period (p : 0 < N) (k : ℕ) : phase N k ^ N = 1 := by
  rw [phase,← Momentum.multiple,(Momentum.primitive p _).mpr (dvd_mul_right _ _)]

lemma phase_reverse (p : 0 < N) (q : k ≤ N) : phase N (N-k) = conj (phase N k) := by
  rw [phase,Nat.cast_sub q,sub_eq_add_neg,Momentum.add,
    (Momentum.primitive p _).mpr (dvd_refl _),one_mul,phase,Momentum.angle_star]

lemma wave_reverse (p : 0 < N) (q : k ≤ N) (n : ℕ) : wave N (N-k) n = wave N k n := by
  rw [wave_pow,phase_reverse p q,← map_pow,Complex.conj_re,← wave_pow]

lemma wave_swap (N k n : ℕ) : wave N k n = wave N n k := by rw [wave,mul_comm,wave]

lemma wave_last (p : 0 < N) (k : ℕ) : wave N k (N-1) = wave N k 1 := by
  rw [wave_swap,wave_reverse p p,wave_swap]

lemma wave_step (N k n : ℕ) :
    (2-omega N k)*wave N k (n+1) = wave N k n + wave N k (n+2) := by
  have e : ((2-omega N k : ℝ):ℂ) * phase N k^(n+1) =
      phase N k^n + phase N k^(n+2) := by
    rw [← phase_sum,pow_succ,pow_succ,pow_succ]
    linear_combination phase N k^n * unit N k
  simpa only [wave_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.add_re] using congrArg Complex.re e

lemma filter_wave (N k n : ℕ) : wave N k (n+1)*filterAt N k =
    (wave N k n + 2*wave N k (n+1) + wave N k (n+2))/4 := by
  unfold filterAt
  linarith only [wave_step N k n]

lemma contact (a : 2 ≤ n) (b : n+2 ≤ N) :
    ∑ k ∈ range N, wave N k n * filterAt N k = 0 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_eq_add_one,filter_wave,← Finset.sum_div,sum_add_distrib,← mul_sum,
    wave_vanish (show 0 < l by omega) (by omega : l < N),
    wave_vanish (show 0 < l+1 by omega) (by omega : l+1 < N),
    wave_vanish (show 0 < l+2 by omega) (by omega : l+2 < N)]
  norm_num

#print axioms phase_period
#print axioms wave_step
#print axioms wave_last
#print axioms contact

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
