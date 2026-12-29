import Whitened
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.HighForm.Series

def c : ℕ → ℝ
  | 0 => 1
  | n+1 => ((n:ℝ)+1/2) / (n+1) * c n

lemma coeff (n : ℕ) : 0 ≤ c n ∧ c n ≤ 1 := by
  induction n with
  | zero => simp [c]
  | succ n ih =>
    rw [c]
    exact ⟨mul_nonneg (by positivity) ih.1,
      mul_le_one₀ ((div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr (by linarith)) ih.1 ih.2⟩

lemma recurrence (n : ℕ) : ((n:ℝ)+1) * c (n+1) = (n+1/2) * c n := by
  rw [c]
  field_simp

def squareSum (n : ℕ) := ∑ k ∈ range (n+1), c k * c (n-k)
def weighted (n : ℕ) := ∑ k ∈ range (n+1), (k:ℝ) * c k * c (n-k)

lemma reflect (n : ℕ) : 2 * weighted n = n * squareSum n := by
  unfold weighted squareSum
  rw [two_mul]
  conv_lhs => rhs; rw [← sum_range_reflect _ (n+1)]
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have t := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.add_sub_cancel,Nat.sub_sub_self t,Nat.cast_sub t]
  ring

lemma reduce (n : ℕ) : weighted (n+1) = weighted n + (1/2)*squareSum n := by
  unfold weighted squareSum
  rw [sum_range_succ',Nat.cast_zero,zero_mul,zero_mul,add_zero,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.cast_succ,recurrence,Nat.add_sub_add_right]
  ring

theorem square_unit (n : ℕ) : squareSum n = 1 := by
  induction n with
  | zero => simp [squareSum,c]
  | succ n ih =>
    have e := reflect (n+1)
    rw [Nat.cast_succ,reduce] at e
    have a := reflect n
    rw [ih] at e a
    apply mul_left_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0)
    linarith

lemma converges {q : ℝ} (lo : 0 ≤ q) (hi : q < 1) :
    Summable (fun n => c n * q^n) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (coeff n).1 (pow_nonneg lo _))
    (fun n => mul_le_of_le_one_left (pow_nonneg lo _) (coeff n).2)
    (summable_geometric_of_lt_one lo hi)

lemma weight_sum {q : ℝ} (n : ℕ) :
    ∑ k ∈ range (n+1), (c k * q^k) * (c (n-k) * q^(n-k)) = q^n := by
  have a : q^n = squareSum n * q^n := by rw [square_unit,one_mul]
  refine Eq.trans ?_ a.symm
  rw [squareSum,sum_mul]
  apply sum_congr rfl
  intro i hi
  have v : q^i * q^(n-i) = q^n := by rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  conv_rhs => rw [← v]
  ring

theorem hasSum_root {q : ℝ} (lo : 0 ≤ q) (hi : q < 1) :
    HasSum (fun n => c n * q^n) (Real.sqrt (1-q))⁻¹ := by
  have a := converges lo hi
  have p (i : ℕ) : 0 ≤ c i * q^i := mul_nonneg (coeff i).1 (pow_nonneg lo i)
  have e := a.tsum_mul_tsum_eq_tsum_sum_range a (a.mul_of_nonneg a p p)
  simp_rw [weight_sum] at e
  rw [tsum_geometric_of_lt_one lo hi] at e
  have b := congrArg Real.sqrt e
  rw [Real.sqrt_mul_self (tsum_nonneg p),Real.sqrt_inv] at b
  exact b ▸ a.hasSum

theorem scaled {u K : ℝ} (hu : 0 < u) (hk : 0 < K) (hi : u ≤ K) :
    HasSum (fun n => (Real.sqrt K)⁻¹ * c n * (1-u/K)^n) (Real.sqrt u)⁻¹ := by
  have h := (hasSum_root (sub_nonneg.mpr ((div_le_one hk).mpr hi))
    (sub_lt_self 1 (div_pos hu hk))).mul_left (Real.sqrt K)⁻¹
  rw [sub_sub_cancel,Real.sqrt_div hu.le,← mul_inv,mul_div_cancel₀ _
    (Real.sqrt_pos.mpr hk).ne'] at h
  simpa only [mul_assoc] using h

end YMCS.HighForm.Series
end
