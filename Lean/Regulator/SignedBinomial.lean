import SpectralRoot

open Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.HighForm.Series

lemma decreasing (n : ℕ) : c (n+1) ≤ c n := by
  rw [c]
  apply mul_le_of_le_one_left (coeff n).1
  exact (div_le_one (by positivity)).mpr (by linarith)

lemma paired {q : ℝ} (h : |q| < 1) (n : ℕ) :
    0 ≤ ∑ i ∈ range (2*n), c i * q^i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,add_assoc]
    apply add_nonneg ih
    rw [pow_succ,← mul_assoc,mul_right_comm (c (2*n+1)),← add_mul]
    have z := (abs_lt.mp h).1.le
    have w := mul_le_mul_of_nonneg_left z (coeff (2*n+1)).1
    exact mul_nonneg (by linarith [decreasing (2*n)]) (by rw [pow_mul]; positivity)

theorem absolute_root {q : ℝ} (h : |q| < 1) :
    HasSum (fun n => c n * q^n) (Real.sqrt (1-q))⁻¹ := by
  have a : Summable (fun n => ‖c n * q^n‖) := by
    simp only [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (coeff _).1]
    exact converges (abs_nonneg q) h
  have e := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (f := fun n => c n*q^n) (g := fun n => c n*q^n) a a
  simp_rw [weight_sum] at e
  rw [tsum_geometric_of_abs_lt_one h] at e
  have k : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show id n ≤ 2*n by simp; omega) tendsto_id
  have pos₀ : 0 ≤ ∑' n, c n*q^n :=
    ge_of_tendsto (a.of_norm.hasSum.tendsto_sum_nat.comp k) (Eventually.of_forall (paired h))
  have b := congrArg Real.sqrt e
  rw [Real.sqrt_mul_self pos₀,Real.sqrt_inv] at b
  exact b ▸ a.of_norm.hasSum

theorem scaled_signed {u K : ℝ} (hu : 0 < u) (hk : 0 < K) (hi : |rate u K| < 1) :
    HasSum (fun n => (Real.sqrt K)⁻¹ * c n * (1-u/K)^n) (Real.sqrt u)⁻¹ := by
  have h := (absolute_root hi).mul_left (Real.sqrt K)⁻¹
  rw [rate,sub_sub_cancel,Real.sqrt_div hu.le,← mul_inv,mul_div_cancel₀ _
    (Real.sqrt_pos.mpr hk).ne'] at h
  simpa only [mul_assoc] using h

end YMCS.HighForm.Series
end
