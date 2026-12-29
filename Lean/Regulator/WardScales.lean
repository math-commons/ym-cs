import WardWords

namespace YMCS.Ward
open Finset Metric
open SpatialCost AbsoluteSeries RowSubstitution AbsoluteComposition
open scoped Classical
noncomputable section

open Real
variable {K t D e : ℝ} {n d : ℕ}

def factor (d : ℕ) (K t : ℝ) := 3 * K^4 * t^d

theorem large (hk : 1 ≤ K) (ht : 0 ≤ t) (hd : d ≤ 4) (hn : d ≤ n) (he : 0 ≤ e) :
    exp (e/2) * (min 1 (K*t)) ^ n ≤ factor d K t * exp e := by
  have kp : 0 < K := by linarith
  have b := pow_le_pow_of_le_one (by positivity : 0 ≤ min 1 (K*t)) (min_le_left _ _) hn
  have c := (pow_le_pow_left₀ (by positivity) (min_le_right (1:ℝ) (K*t)) d)
  have a : (min 1 (K*t)) ^ n ≤ 3 * K^4 * t^d := by
    refine (b.trans c).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ hk hd).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))) (by positivity)
  rw [mul_comm,factor]
  exact mul_le_mul a (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by positivity)

theorem few (hk : 1 ≤ K) (ht : 0 ≤ t) (hn : n ≤ 3) (he : 0 ≤ e) :
    exp (e/2) * (K*t*exp (e/6)) ^ n ≤ K^4 * t^n * exp e := by
  rw [mul_pow,mul_pow,mul_left_comm,← exp_nat_mul,← exp_add]
  refine mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk (by omega)) (by positivity))
    (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
  have h : (n:ℝ) ≤ 3 := by exact_mod_cast hn
  nlinarith

theorem one_more (hk : 1 ≤ K) (ht : 0 ≤ t) (hn : n ≤ 3) (he : 0 ≤ e) :
    exp (e/2) * (K*t*exp (e/6)) ^ n * (n*t) ≤ factor (n+1) K t * exp e := by
  have h : (n:ℝ) ≤ 3 := by exact_mod_cast hn
  refine (mul_le_mul (few hk ht hn he) (mul_le_mul_of_nonneg_right h ht)
    (by positivity) (by positivity)).trans_eq ?_
  rw [factor,pow_succ]
  ring

theorem two_more (hk : 1 ≤ K) (ht : 0 ≤ t) (he : 0 ≤ e) :
    exp (e/2) * (K*t*exp (e/6)*t)^2 ≤ factor 4 K t * exp e := by
  rw [mul_pow,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (few hk ht (by decide : 2 ≤ 3) he)
    (sq_nonneg _)).trans ?_
  refine le_trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 3)) ?_
  rw [factor]
  exact le_of_eq (by ring)

end
end YMCS.Ward
