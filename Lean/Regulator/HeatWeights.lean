import HeatFiber
set_option autoImplicit false
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace YMCS.Conditioning
variable {I J : Type} [Fintype I] {K C δ : ℝ}

variable (P : Cell I J δ)

lemma cost_nn {a : I → ℝ} (h : ∀ i, 0 ≤ a i) : 0 ≤ cost P a :=
  sum_nonneg fun i _ => mul_nonneg (zero_le_one.trans (P.floor i)) (h i)

lemma local_charge {a r : I → ℝ} (h : ∀ i, 0 ≤ a i) (p : 0 ≤ C)
    (near : ∀ i, P.near i → r i ≤ C*(δ*a i+other P a i))
    (far : ∀ i, ¬P.near i → r i ≤ C*a i) :
    ∑ i, r i ≤ 2*C*δ * cost P a := by
  have m (i : I) : r i ≤ C*(δ*(P.weight i*a i)+other P a i) := by
    by_cases e : P.near i
    · exact (near i e).trans (mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (h i) (P.floor i)) P.small.le) _) p)
    · have q : 0 ≤ other P a i := sum_nonneg fun j _ =>
        mul_nonneg (by split <;> norm_num) (h j)
      refine (far i e).trans (mul_le_mul_of_nonneg_left ?_ p)
      rw [← mul_assoc]
      exact (le_mul_of_one_le_left (h i) (P.remote i e)).trans (le_add_of_nonneg_right q)
  refine (sum_le_sum fun i _ => m i).trans ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (add_le_add_right (pay P a h) _) p).trans_eq ?_
  unfold cost
  ring

/-- L and L' are the vectors of coordinate Lipschitz constants before
and after a uniformly random conditional update. -/
lemma contract {a b : I → ℝ} (h : ∀ i, 0 ≤ a i) {T : I → I → ℝ}
    (row : ∀ i, ∑ j, P.weight j*T i j ≤ P.weight i/2)
    (change : ∀ j, K*b j ≤ (K-1)*a j+∑ i, T i j*a i) :
    K * cost P b ≤ (K-1/2)*cost P a := by
  have u : (∑ j, P.weight j * ∑ i, T i j*a i) ≤ (1/2)*cost P a := by
    simp only [mul_sum]
    rw [sum_comm]
    unfold cost
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    simp only [← mul_assoc,← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (h i)
    exact (row i).trans_eq (by ring)
  have y : K * cost P b ≤ (K-1)*cost P a + ∑ j, P.weight j * ∑ i, T i j*a i := by
    unfold cost
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [mul_left_comm K,mul_left_comm (K-1),← mul_add]
    exact mul_le_mul_of_nonneg_left (change j) (zero_le_one.trans (P.floor j))
  linarith only [y,u]

end YMCS.Conditioning
end
