import NearResponse

open Filter Finset Topology
open scoped Classical
namespace YMCS.Degrees
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost MeanSeries Evaluation
variable {J : Type*}


variable {y : ℝ} (p : 0 ≤ y) (h : y ≤ 1)

lemma fit_power (n : ℕ) (p : 0 ≤ y) (h : y ≤ 1) : |y^n| ≤ 1 := by
  rw [abs_of_nonneg (pow_nonneg p _)]
  exact pow_le_one₀ p h

def dilate (y : ℝ) (F : Series J) := twist (fun n => y^n) F

include p h

theorem dilate_read (F : Series J) (u : J → ℝ) (hu : ∀ j, |u j| ≤ 1) :
    evaluate (unitPoint u hu) (dilate y F) = ray u F y := by
  change (∑' m, Occurrence.power (fun i => u i) m * entry m (dilate y F)) = _
  refine tsum_congr fun m => ?_
  rw [dilate,twist_entry (fun n => fit_power n p h),Complex.ofReal_pow,mul_left_comm]

theorem dilate_cost (w : Weight (J →₀ ℕ)) (F : Series J) (d : ℕ) :
    cost w (dilate y (fromDegree d F)) ≤ y^d * cost w F := by
  rw [cost,cost,← tsum_mul_left]
  apply (SpatialCost.converges w _).tsum_le_tsum _ ((SpatialCost.converges w F).mul_left _)
  intro m
  rw [dilate,twist_entry (fun n => fit_power n p h),fromDegree,select_entry,mul_left_comm (y^d)]
  apply mul_le_mul_of_nonneg_left _ (SpatialCost.pos _ _)
  split
  next t =>
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one p h t) (norm_nonneg _)
  next => simp; positivity

end
end YMCS.Degrees
