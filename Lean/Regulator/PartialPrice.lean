import EraseWeight

open Filter Finset Topology
open scoped Classical
namespace YMCS.SeriesGradient
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation
variable {J : Type} (F : Series J) (m : J →₀ ℕ) (i : J)
  (u : J → ℝ)

open Real Metric
variable {Y : Type} [PseudoMetricSpace Y] [Finite Y] (q : J → Y) {r : ℝ} (h : 0 ≤ r)
    (x : Y)


lemma partial_price :
    cost (w q h {q i}) (partialTerm F m i) ≤
      exp (-r * dist (q i) x) * ((w q (add_nonneg h h) {x}).val m * ‖entry m F‖) := by
  let D := exp (-r * dist (q i) x) * ((w q (add_nonneg h h) {x}).val m * ‖entry m F‖)
  have n : 0 ≤ D := mul_nonneg (exp_pos _).le (mul_nonneg (pos _ _) (norm_nonneg _))
  refine (sumCost _ _ _).trans (le_trans (sum_le_sum (g :=
    fun _ => D * (1/2:ℝ)^((slots m).card-1)) ?_) ?_)
  · intro z hz
    rw [piece]
    split
    · rename_i e
      subst i
      rw [word,atomCost,norm_mul,norm_pow,← card_erase_of_mem hz]
      have b : ‖(1/4:ℂ)‖ ≤ 1/2 := by norm_num
      have a := weight m q h x z hz
      dsimp [D]
      refine (mul_le_mul a (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (norm_nonneg _) b _) (norm_nonneg _)) (by positivity)
        (mul_nonneg (exp_pos _).le (pos _ _))).trans_eq ?_
      ring
    rw [zeroCost]; positivity
  rw [sum_const,nsmul_eq_mul,mul_left_comm]
  exact mul_le_of_le_one_right n (charge _)

theorem partial_bound : Summable (fun m => partialTerm F m i) ∧
    cost (w q h {q i}) (partialRow F i) ≤
      exp (-r * dist (q i) x) * cost (w q (add_nonneg h h) {x}) F := by
  have a := (SpatialCost.converges (w q (add_nonneg h h) {x}) F).hasSum.mul_left
    (exp (-r * dist (q i) x))
  have b : Summable (fun m => partialTerm F m i) :=
    a.summable.of_norm_bounded (fun m => (boundNorm _ _).trans (partial_price F m i q h x))
  exact ⟨b,sumLimit _ b.hasSum a (fun _ => mul_nonneg (exp_pos _).le
    (mul_nonneg (pos _ _) (norm_nonneg _))) (fun m => partial_price F m i q h x)⟩

end
end YMCS.SeriesGradient
