import GibbsProducts
import CountableRows
import Mathlib.Analysis.Complex.ExponentialBounds
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Vertices Conditioning Function
variable {I J E α : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    (V : Input I α E ℂ) (P : Parameters) (v : α → ℂ)
    {N b R : ℝ} {A : Cover I J N}

lemma support_gain (n : ℕ) : 2304*(n:ℝ) ≤ exp (8*n) := by
  have u : (2304:ℝ) ≤ exp 8 := by
    have t := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (show 2.7 ≤ exp 1 by linarith only [exp_one_gt_d9]) 8
    rw [← Real.exp_nat_mul] at t
    norm_num at t
    linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one,mul_add,mul_one,exp_add]
    by_cases h : n = 0
    · simpa [h] using u
    have k : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    linarith only [ih,k,mul_le_mul_of_nonneg_left (show 2 ≤ exp 8 by linarith only [u])
      (exp_pos (8*(n:ℝ))).le]

lemma degree_gain {z : ℝ} (p : 0 ≤ z) (q : z ≤ 1/4) {n : ℕ} (h : 1 ≤ n) :
    ((n:ℝ)+2)^2 * z^n ≤ 9*z := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    rw [Nat.cast_succ,pow_succ z,← mul_assoc,mul_right_comm]
    exact (mul_le_mul_of_nonneg_right
      (show ((n:ℝ)+1+2)^2*z ≤ (n+2)^2 by
        nlinarith only [mul_le_mul_of_nonneg_left q (sq_nonneg ((n:ℝ)+1+2)),
          Nat.cast_nonneg (α := ℝ) n,sq_nonneg (n:ℝ)]) (pow_nonneg p n)).trans ih

lemma ratio_small : P.δ/P.r ≤ 1/4 := by
  rw [div_le_iff₀ P.rp]
  exact (le_mul_of_one_le_left (P.tp.le.trans P.td) P.hc).trans ((div_le_iff₀ P.rp).mp P.ball)

lemma radius_one : 1 ≤ P.δ/P.t :=
  (le_div_iff₀ P.tp).mpr (by simpa using P.td)

def price (a : α) := 9*(P.δ/P.r) * (‖v a‖ * V.charge P a)

lemma price_nn (a : α) : 0 ≤ price V P v a :=
  mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (P.tp.le.trans P.td) P.rp.le))
    (mul_nonneg (norm_nonneg _) (V.charge_nn P a))

def amplitude (R : ℝ) (a : α) :=
  (v a * V.coeff a).re * (P.t ^ V.p a * R ^ V.d a)

/-- A single price dominates both the first and second finite
differences, including for the surplus-two classical labels. -/
theorem degree (a : α) (r : 1 ≤ R) (q : R ≤ P.δ/P.t) :
    |amplitude V P v R a| *(V.d a:ℝ)^2 ≤ price V P v a*R^2 := by
  have y : 0 < R := zero_lt_one.trans_le r
  have p := P.tp
  have t := P.rp
  have k : V.d a ≤ V.p a+2 := by rcases V.extra a with h|h <;> omega
  have n : (V.d a:ℝ) ≤ V.p a+2 := by exact_mod_cast k
  have u : P.t*R ≤ P.δ := by rw [mul_comm]; exact (le_div_iff₀ p).mp q
  have w := degree_gain (div_nonneg (P.tp.le.trans P.td) P.rp.le)
    (ratio_small P) (V.pos a)
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)] at w
  have i := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) n 2)
    (pow_le_pow_left₀ (by positivity) u (V.p a)) (by positivity) (by positivity)
  rw [mul_pow] at i
  have f := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r k)
    (pow_nonneg p.le (V.p a))
  rw [pow_add] at f
  unfold amplitude
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ P.t^V.p a*R^V.d a)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (Complex.abs_re_le_norm _)
    f (by positivity) (norm_nonneg _)) (by positivity)).trans ?_
  rw [norm_mul]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right (i.trans w)
    (by positivity : 0 ≤ (‖v a‖*‖V.coeff a‖)*R^2)).trans_eq ?_)
  · ring
  · unfold price Input.charge
    ring

end YMCS.Gibbs
end
