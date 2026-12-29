import ExteriorRectangle
/-! Iteration at rank one. Energies here correspond to the dimensionless
time of the trace F. Divide energy differences by R for physical lengths. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

variable {T m : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

def rate := log (100/81 : ℝ)

lemma rate_pos : 0 < rate := log_pos (by norm_num : 1 < (100:ℝ)/81)

def budget (m t : ℝ) := exp (-m*t) / 324

lemma unit_budget : budget rate 1 = 1/400 := by
  rw [budget,mul_one,rate,exp_neg,exp_log (by norm_num : (0:ℝ) < 100/81)]
  norm_num

lemma budget_small (hm : 0 ≤ m) (ht : 0 < t) : budget m t ≤ 1/18 := by
  have q : exp (-m*t) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  unfold budget
  linarith

lemma budget_step (m t : ℝ) : budget m (2*t) = 324*(budget m t)^2 := by
  rw [budget,budget,show -m*(2*t) = -m*t + -m*t by ring,exp_add]
  ring

theorem iterate (w : Trace F) (hm : 0 ≤ m) (s : 2 ≤ T)
    (h : control F 1 T (budget m 1)) (n : ℕ) :
    control F (2^n) (2^n*T) (budget m (2^n)) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have q : 2 * (2:ℝ)^n ≤ 2^n * T := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left s (by positivity)
    rw [pow_succ',mul_assoc, budget_step]
    exact propagate w (by positivity) q (by unfold budget; positivity)
      (budget_small hm (by positivity)) ih

lemma expand_square (w : Trace F) (a : 0 < t) (s : 2*t ≤ T) (g : 0 ≤ ε)
    (h : control F t T ε) (j : ℕ) : control F t (2^j*T) (9^j*ε) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have e := s.trans (le_mul_of_one_le_left (show 0 ≤ T by linarith)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)))
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
    exact enlarge w a e (by positivity) ih

lemma excited_tail (w : HeatList f X) (ht : 0 < t) (hm : 0 ≤ m)
    (h : miss f t ≤ budget m t) :
    rest X 1 t / (X 0 ^ t) ≤ exp (-m*t) / 162 := by
  have q := (rest_linear w ht).trans (mul_le_mul_of_nonneg_left h (exp_pos _).le)
  have small := (rest_linear w ht).trans
    (mul_le_mul_of_nonneg_left (h.trans (budget_small hm ht)) (exp_pos _).le)
  have e : exp (f t) ≤ 2 * X 0 ^ t := by linarith [top_plus w ht,exp_pos (f t)]
  apply (div_le_iff₀ (rpow_pos_of_pos w.top t)).mpr
  refine q.trans ((mul_le_mul_of_nonneg_right e (by unfold budget; positivity)).trans ?_)
  unfold budget
  exact le_of_eq (by ring)

lemma spectral_gap (w : HeatList f X) (ht : 0 < t)
    (h : rest X 1 t / (X 0 ^ t) ≤ exp (-m*t) / 162) {j : ℕ}
    (hj : 1 ≤ j) (u : 0 < X j) : m ≤ energy X j - energy X 0 := by
  have a : exp (-t * (energy X j - energy X 0)) ≤ exp (-m*t) := by
    rw [mul_sub,exp_sub,heat_term u,heat_term w.top]
    refine (div_le_div_of_nonneg_right
      ((rpow_le_rpow (w.1 j) (w.2.1 hj) ht.le).trans (w.rest_lower 1 ht))
      (rpow_nonneg (w.1 _) _)).trans (h.trans ?_)
    linarith [exp_pos (-m*t)]
  have p := exp_le_exp.mp a
  apply le_of_mul_le_mul_left _ ht
  linarith

end Exterior
end YMCS.Five
end
