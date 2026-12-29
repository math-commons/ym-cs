import SlotSlope

open Filter Finset Topology
open scoped Classical
namespace YMCS.SeriesGradient
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation
variable {J : Type} [Fintype J] (F : Series J) (m : J →₀ ℕ) (i : J)
  (u : J → ℝ)


def evaluateReal (F : Series J) (u : J → ℝ) := ∑' m, term F m u

omit [Fintype J] in
lemma eval_eq (h : ∀ j, |u j| ≤ 1) :
    evaluateReal F u = evaluate (unitPoint u h) F := by
  change _ = ∑' m, Occurrence.power (fun i => u i) m * entry m F
  refine tsum_congr fun m => ?_
  simp only [term,slots,prod_sigma,prod_const,card_range,Occurrence.power,Finsupp.prod]
  exact mul_comm _ _

omit [Fintype J] in
lemma sum_terms (h : ∀ j, |u j| ≤ 1) :
    Summable fun m => term F m u := by
  refine (absolute F).1.of_norm_bounded ?_
  intro m
  rw [term,norm_mul,norm_prod]
  exact mul_le_of_le_one_right (norm_nonneg _) (prod_le_one (fun _ _ => norm_nonneg _)
    (fun i _ => by simpa using h i.1))

lemma sum_slopes (h : ‖u‖ ≤ 1/2) : Summable fun m => slope F m u :=
  (absolute F).1.of_norm_bounded fun m => slope_norm F m u h

theorem derivative (a : ‖u‖ < 1/2) :
    HasFDerivAt (evaluateReal F) (∑' m, slope F m u) u := by
  have h : u ∈ Metric.ball (0 : J → ℝ) (1/2) := by simpa using a
  refine hasFDerivAt_tsum_of_isPreconnected (f := term F) (f' := slope F)
    (absolute F).1 Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (fun m x _ => term_deriv F m x) (fun m x hx => slope_norm F m x ?_)
    h (sum_terms F u ?_) h
  · simpa using le_of_lt (Metric.mem_ball.mp hx)
  intro j
  exact (norm_le_pi_norm u j).trans (a.le.trans (by norm_num))

end
end YMCS.SeriesGradient
