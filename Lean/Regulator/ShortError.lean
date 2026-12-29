import ShortPowers
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j : ℕ} {x : ℝ} {f : ℕ → ℝ}

lemma price (k : ℕ) : ((1:ℝ)/4)^(2*k) * 2^(3*k) = (1/2)^k := by
  rw [pow_mul,pow_mul,← mul_pow]
  norm_num

theorem approx_power (h : 0 ≤ x) (b : x ≤ 1) (a : u+2*k ≤ q) :
    |x^(q+3*k) - truncate (fun n => x^n) q k| ≤ x^u * (1/2)^k := by
  rw [complete,truncate,← sum_sub_distrib,← price,← mul_assoc]
  have t : (2:ℝ)^(3*k) = ∑ i ∈ range (3*k+1), ((3*k).choose i:ℝ) := by
    exact_mod_cast (Nat.sum_range_choose (3*k)).symm
  rw [t,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  by_cases w : i ≤ 2*k
  · rw [if_pos w,sub_self,abs_zero]
    positivity
  rw [if_neg w,sub_zero,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (3*k).choose i)]
  exact mul_le_mul_of_nonneg_right (term h b a (by omega)) (by positivity)

lemma delta_sum {ι : Type} [Fintype ι] (g : ι → ℕ → ℝ) (q i : ℕ) :
    delta (fun n => ∑ s, g s n) q i = ∑ s, delta (g s) q i := by
  unfold delta
  simp_rw [sum_mul]
  rw [sum_comm]

lemma truncate_sum {ι : Type} [Fintype ι] (g : ι → ℕ → ℝ) (q k : ℕ) :
    truncate (fun n => ∑ s, g s n) q k = ∑ s, truncate (g s) q k := by
  unfold truncate
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro i _
  by_cases h : i ≤ 2*k
  · simp only [if_pos h,delta_sum,sum_mul]
  simp [h]

end
end YMCS.Torus.ShortTrace
