import CurlAverage

/-!
# Oriented finite difference of the periodic clover Green function

Take the negative centered time derivative. The finite Fourier transform
includes the exceptional transverse mode. It is regular there because the
derivative annihilates the constant mode *before* one divides by the
Laplacian.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Odd
open Fourier
variable {s : ℝ} {N n : ℕ}

def gradient (s : ℝ) (N n : ℕ) :=
  (screened s N (n-1) - screened s N (n+1)) / 2

lemma root_diff (h : 0 < s) {k : ℕ} (a : 0 < k) :
    small s^(k-1) - small s^(k+1) = discriminant s * small s^k := by
  have d : discriminant s = large s - small s := by unfold small large; ring
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  rw [Nat.succ_eq_add_one,Nat.add_sub_cancel,d,pow_succ _ (i+1),pow_succ]
  linear_combination -(small s^i) * factor h.le

theorem gradient_formula (h : 0 < s) (a : 2 ≤ n) (b : n+2 ≤ N) :
    gradient s N n = (1+s/4) *
      ((small s^n - small s^(N-n)) / (1-small s^N)) / 2 := by
  rw [gradient, screened_eq h (by omega) (by omega),screened_eq h (by omega) (by omega),
    ← mul_sub,green,green,← sub_div]
  have e : (small s^(n-1) + small s^(N-(n-1))) - (small s^(n+1) + small s^(N-(n+1))) =
      discriminant s * (small s^n - small s^(N-n)) := by
    rw [show N-(n-1) = N-n+1 by omega,show N-(n+1) = (N-n)-1 by omega]
    linear_combination root_diff h (show 0 < n by omega) - root_diff h (show 0 < N-n by omega)
  rw [e,denominator,mul_div_mul_left _ _ (discr_pos h).ne']

lemma image_bound {r : ℝ} (p : 0 < r) (q : r < 1) (a : 0 < n) (b : 4*n ≤ N) :
    r^n / 2 ≤ (r^n - r^(N-n)) / (1-r^N) := by
  have v : r^(N-n) = r^n * r^(N-2*n) := by rw [← pow_add,show n+(N-2*n)=N-n by omega]
  have u : r^(2*(N-2*n)) ≤ r^N :=
    pow_le_pow_of_le_one p.le q.le (show N ≤ 2*(N-2*n) by omega)
  rw [mul_comm 2,pow_mul] at u
  have w : (1-r^N) / 2 ≤ 1-r^(N-2*n) := by
    nlinarith only [u,sq_nonneg (1-r^(N-2*n))]
  rw [le_div_iff₀ (sub_pos.mpr (pow_lt_one₀ p.le q (by omega : N ≠ 0))),v]
  linarith only [mul_le_mul_of_nonneg_left w (pow_pos p n).le]

lemma positive_mass (h : 0 < s) (a : 2 ≤ n) (b : 4*n ≤ N) :
    small s^n / 4 ≤ gradient s N n := by
  rw [gradient_formula h a (by omega)]
  have t := image_bound (small_pos h) (small_lt h) (show 0 < n by omega) b
  have w := mul_le_mul_of_nonneg_left t (by linarith : 0 ≤ 1+s/4)
  linarith only [w,mul_nonneg h.le (pow_pos (small_pos h) n).le]

lemma as_sum (s : ℝ) (N n : ℕ) :
    gradient s N n =
      (∑ k ∈ range N, (wave N k (n-1) - wave N k (n+1)) *
        filterAt N k / (s + omega N k)) / N / 2 := by
  simp only [gradient,screened,sub_mul,sub_div,sum_sub_distrib]

lemma regular_zero (N n : ℕ) : ContinuousAt (fun s => gradient s N n) 0 := by
  simp_rw [as_sum]
  apply ContinuousAt.div_const
  apply ContinuousAt.div_const
  rw [ContinuousAt]
  apply tendsto_finsetSum
  intro k hk
  by_cases hz : k = 0
  · subst k
    simp [wave,FiveBox.Momentum.angle]
  have v : (0:ℝ) + omega N k ≠ 0 := by
    rw [zero_add]
    exact (omega_pos (Nat.pos_of_ne_zero hz) (mem_range.mp hk)).ne'
  exact continuousAt_const.div (continuousAt_id.add continuousAt_const) v

/-- Uniform even at zero transverse frequency. -/
theorem lower (h : 0 ≤ s) (a : 2 ≤ n) (b : 4*n ≤ N) :
    small s^n / 4 ≤ gradient s N n := by
  rcases h.eq_or_lt with e|u
  · subst s
    have c : Continuous (fun t => small t ^ n / 4) := by unfold small discriminant; fun_prop
    exact le_of_tendsto_of_tendsto (c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((regular_zero N n).tendsto.mono_left nhdsWithin_le_nhds)
      (show ∀ᶠ t in 𝓝[>] (0:ℝ), small t^n / 4 ≤ gradient t N n from
        (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).mono fun _ d => positive_mass d a b)
  exact positive_mass u a b

#print axioms gradient_formula
#print axioms regular_zero
#print axioms lower
end YMCS.Marked.FiniteLevel.MixedUV.Axial.Odd
end
