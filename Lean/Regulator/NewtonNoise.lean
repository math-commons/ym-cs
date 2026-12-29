import ShortWilson
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j r : ℕ} {x : ℝ} {f g : ℕ → ℝ} {A B : ℝ}

lemma delta_noise (h : ∀ j, j ≤ i → |f j - g j| ≤ A) :
    |delta f 0 i - delta g 0 i| ≤ A*2^i := by
  have t : (2:ℝ)^i = ∑ j ∈ range (i+1), (i.choose j:ℝ) := by
    exact_mod_cast (Nat.sum_range_choose i).symm
  rw [t,mul_sum,delta,delta,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j hj
  rw [← sub_mul,← sub_mul,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (i.choose j)),zero_add]
  exact mul_le_mul_of_nonneg_right (h _ (by simpa using mem_range.mp hj)) (Nat.cast_nonneg _)

lemma truncate_noise (a : 0 ≤ A) (h : ∀ j, j ≤ 2*k → |f j - g j| ≤ A) :
    |truncate f 0 k - truncate g 0 k| ≤ A*32^k := by
  have t : (2:ℝ)^(3*k) = ∑ i ∈ range (3*k+1), ((3*k).choose i:ℝ) := by
    exact_mod_cast (Nat.sum_range_choose (3*k)).symm
  rw [show (32:ℝ)^k = 2^(2*k)*2^(3*k) by rw [pow_mul,pow_mul,← mul_pow]; norm_num,
    ← mul_assoc,t,mul_sum,truncate,truncate,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  by_cases b : i ≤ 2*k
  · rw [if_pos b,if_pos b,← sub_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((3*k).choose i))]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact (delta_noise (fun _ v => h _ (v.trans b))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) b) a)
  rw [if_neg b,if_neg b,sub_self,abs_zero]
  positivity

end
end YMCS.Torus.ShortTrace
