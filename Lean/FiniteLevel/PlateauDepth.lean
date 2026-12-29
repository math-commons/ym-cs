import PlateauPopulation
import PlateauIterate
import PackSize
/-!
# A logarithmic number of doublings in the previous exterior error budget
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Plateau
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {r n m k K i j : ℕ} {x y t s h d D B R C b ε δ z u v : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X : ℕ → ℝ}
open ThinDisk ThinDisk.Pack

def doublings (r : ℕ) := Nat.clog 2 ⌈need r / 4⌉₊
def widths (r : ℕ) := Nat.clog 2 (r+1)

lemma widths_enough (r : ℕ) :
    2*degree r ≤ (2:ℝ)^widths r * 3 := by
  have c : degree r ≤ (2:ℝ)^widths r := by
    rw [degree_cast]
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (r+1)
  linarith [degree_one r]

lemma depth_enough (r : ℕ) : need r ≤ 4*(2:ℝ)^doublings r := by
  have c : (⌈need r / 4⌉₊:ℝ) ≤ (2:ℝ)^doublings r := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈need r / 4⌉₊
  linarith only [c,Nat.le_ceil (need r / 4)]

lemma small_rate (q : δ ≤ 1/128) (p : 0 ≤ δ) (i : 0 < K) :
    2*δ^K ≤ exp (-(4*K)) := by
  have a : 1/64 ≤ exp (-4) := by
    rw [exp_neg,le_inv_comm₀ (by norm_num) (by positivity)]
    have e := pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_d9.le 4
    have u : exp 4 = exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [u]
    norm_num
    linarith only [e,u]
  have b : 2*δ ≤ exp (-4) := by linarith
  rw [show -(4*(K:ℝ)) = K*(-4) by ring,Real.exp_nat_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) b K)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) i) (by positivity)

lemma budget (r : ℕ) (q : δ ≤ 1/128) (p : 0 ≤ δ) :
    degree r ^ (r+1) * (2*δ^(2^doublings r : ℕ)) ≤ reserve r 0 := by
  have b : degree r ≤ upper r := by
    have y := log_nonneg (degree_one r)
    rw [upper,le_div_iff₀ (exp_pos _)]
    exact mul_le_of_le_one_right (zero_le_one.trans (degree_one r))
      (exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold ThinDisk.rate;positivity)))
  refine le_trans ?_ (need_fits r)
  have l := one_pos.trans_le (degree_one r)
  apply mul_le_mul (pow_le_pow_left₀ l.le b _) _ (by positivity) (pow_nonneg (l.le.trans b) _)
  refine (small_rate q p (by positivity : 0 < (2:ℕ)^doublings r)).trans (exp_le_exp.mpr ?_)
  push_cast
  exact neg_le_neg (depth_enough r)

#print axioms widths_enough
#print axioms depth_enough
#print axioms small_rate
#print axioms budget
end YMCS.Marked.FiniteLevel.Plateau
