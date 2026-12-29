import ExtentEstimate

open Filter Finset Topology MeasureTheory
open scoped Classical
namespace YMCS.SpatialLog
noncomputable section
open Vertices CountableRows Occurrence OccurrenceRange Masked RootSplit Activities
variable {ι α E Y : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq α]
    [PseudoMetricSpace Y] [DecidableEq Y] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [Countable α] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Input ι α E ℂ) (P : Parameters) (μ : Measure E) [μ.IsAddHaarMeasure]
    (dim : Module.finrank ℝ E = 3) (row : Row V P) (slack : P.t < P.u)
    (p : ι → Y) {σ : ℝ} (hs : 0 ≤ σ)
    {v : α → ℂ}


include dim row slack hs in
theorem log_supports (h : ∀ a, ‖v a‖ * Real.exp (σ * size p (V.S a)) ≤ 1) (x : ι) :
    ∑ T, ‖parts V P μ v x T‖ * Real.exp (σ * extent p x T) ≤ (P.t/P.u)^2 := by
  obtain ⟨b,e,_⟩ := coefficients V P μ dim row slack (mem_univ x)
  refine le_trans (group_price (fun m : α →₀ ℕ => sites V.S m.support)
    (values V P μ v x) (fun T => Real.exp (σ * extent p x T)) _ b
    (fun _ => (Real.exp_pos _).le) ?_) e
  intro m
  by_cases z : coeff V P μ univ x m = 0
  · simp [values,z]
  have u := extent_le V P μ dim row slack p x m z
  have w := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left u hs)) (norm_nonneg (power v m))
  rw [values,norm_mul,mul_right_comm]
  exact mul_le_of_le_one_left (norm_nonneg _) (w.trans (weighted h m))

end
end YMCS.SpatialLog
