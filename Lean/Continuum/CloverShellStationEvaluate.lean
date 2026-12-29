import CloverShellStationMonomial
/-! A localized evaluation estimate for the actual absolutely summable stationary series at closed unit arguments. -/
set_option autoImplicit false
open Filter Finset
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
noncomputable section
open YMCS.AbsoluteSeries YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.AbsoluteComposition
variable {I J Y : Type} [PseudoMetricSpace Y] [Finite Y] {p : J → Y}
  {r a : ℝ} {x : Y}

lemma price_point (u : J → ℝ) (h : ∀ i, |u i| ≤ 1) (h₀ : ∀ i : J, |(0:J → ℝ) i| ≤ 1)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (b : ∀ j, |u j| ≤ a * Real.exp (r*dist (p j) x))
    (m : J →₀ ℕ) :
    ‖(unitPoint u h).atM m - (unitPoint 0 h₀).atM m‖ ≤ a * (w p hr {x}).val m := by
  by_cases z : m = 0
  · rw [z,Value.zero,Value.zero,sub_self,norm_zero]
    exact mul_nonneg ha (zero_le_one.trans ((w p hr {x}).unit _))
  obtain ⟨j,g⟩ := Finsupp.support_nonempty_iff.mpr z
  have v := pick_factor 0 h₀ g
  simp only [Pi.zero_apply,abs_zero] at v
  rw [norm_eq_zero.mp (le_antisymm v (norm_nonneg _)),sub_zero]
  refine (pick_factor u h g).trans ((b j).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hr)) ha))
  exact Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded
    (Or.inr ⟨j,g,rfl⟩) (Or.inl rfl)

theorem priced_evaluation (u : J → ℝ) (h : ∀ i, |u i| ≤ 1) (h₀ : ∀ i : J, |(0:J → ℝ) i| ≤ 1)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (b : ∀ j, |u j| ≤ a * Real.exp (r*dist (p j) x))
    (F : Series J) :
    ‖evaluate (unitPoint u h) F - evaluate (unitPoint 0 h₀) F‖ ≤ a * cost (w p hr {x}) F := by
  change ‖Evaluation.value _ F - Evaluation.value _ F‖ ≤ _
  rw [Evaluation.value,Evaluation.value,← (Evaluation.converges _ F).tsum_sub
    (Evaluation.converges _ F),cost,← tsum_mul_left]
  refine (tsum_of_norm_bounded ((SpatialCost.converges (w p hr {x}) F).mul_left a).hasSum ?_)
  intro m
  rw [← sub_mul,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (price_point u h h₀ hr ha b m) (norm_nonneg _)

end
end YMCS.Torus.Vacuum.Forest
