import CoreTail
set_option autoImplicit false
open Finset Filter
open scoped Topology Classical
namespace YMCS.FixedSeries
noncomputable section
open AbsoluteSeries AbsoluteComposition Ward
variable {X : Type*} [Fintype X] {F : Series X} {u : X → ℝ} {c K : ℝ}
variable {ι : Type*} {L : Filter ι}

lemma truncation (p : 0 ≤ c) (q : c ≤ 1) (h : ∀ i, |u i| ≤ c)
    (d : ℕ) (F : Series X) :
    ‖Scalar.value F u - cut d F u‖ ≤ ‖F‖*c^d := by
  let f := fun m => if m ∈ finite X d then piece F u m else 0
  have a : HasSum f (∑ m ∈ finite X d, f m) :=
    hasSum_sum_of_ne_finset_zero (fun m e => by simp [f,e])
  have t : (∑ m ∈ finite X d, f m) = cut d F u :=
    sum_congr rfl fun m e => if_pos e
  rw [t] at a
  have w := (total p q h F).sub a
  rw [← w.tsum_eq]
  refine (norm_tsum_le_tsum_norm w.summable.norm).trans
    ((w.summable.norm.tsum_le_tsum ?_ ((absolute F).1.mul_right (c^d))).trans ?_)
  · intro m
    by_cases g : m ∈ finite X d
    · simp only [f,if_pos g,sub_self,norm_zero]
      positivity
    simp only [f,if_neg g,sub_zero,piece,norm_mul]
    exact mul_le_mul_of_nonneg_left ((mono p h m).trans (pow_le_pow_of_le_one p q
      (outside g))) (norm_nonneg _)
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (absolute F).2 (pow_nonneg p _)

lemma centered_cut (d : ℕ) (F : Series X) (u : X → ℝ) :
    cut d F u - cut d F 0 =
      ∑ m ∈ finite X d, entry m F * (mon u m - mon 0 m) := by
  simp only [cut,piece,mul_sub,sum_sub_distrib]

end
end YMCS.FixedSeries
