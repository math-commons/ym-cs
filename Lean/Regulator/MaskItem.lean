import SplitBudget

open Filter Finset Topology MeasureTheory
open scoped Classical
namespace YMCS.JointMasks
noncomputable section
open Vertices CountableRows Occurrence OccurrenceRange Masked RootSplit Activities
open AbsoluteSeries Evaluation SpatialCost RowSubstitution
variable {ι α E Y J : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq α]
    [PseudoMetricSpace Y] [DecidableEq Y] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [Countable α] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Input ι α E ℂ) (P : Parameters) (μ : Measure E) [μ.IsAddHaarMeasure]
    (dim : Module.finrank ℝ E = 3) (row : Row V P) (slack : P.t < P.u)
    (p : ι → Y) (q : J → Y) (γ : α → J →₀ ℕ)
    {L : α → Finset Y} {D : α → ℝ} {σ : ℝ} (hs : 0 ≤ σ)
    {v : α → ℂ}

variable [Finite Y]

omit [Countable α] [DecidableEq α] in
theorem plain {D : α → ℝ} (hs : 0 ≤ σ) (nn : ∀ a, 0 ≤ D a)
    (h : ∀ a, ‖v a‖ * Real.exp (σ * D a) ≤ 1) (a : α) : ‖v a‖ ≤ 1 :=
  (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (mul_nonneg hs (nn a)))).trans (h a)

include dim row slack hs in
theorem item_budget (x : ι)
    (inc : ∀ a, ∀ j ∈ V.S a, p j ∈ L a)
    (uses : ∀ a, ∀ j ∈ (γ a).support, q j ∈ L a)
    (nn : ∀ a, 0 ≤ D a) (diam : ∀ a, ∀ y ∈ L a, ∀ z ∈ L a, dist y z ≤ D a)
    (h : ∀ a, ‖v a‖ * Real.exp (σ * D a) ≤ 1) :
    ∀ m, cost (w q hs (frame p x (sites V.S m.support))) (item V P μ γ v x m)
      ≤ ‖coeff V P μ univ x m‖ := by
  intro m
  rw [item,atomCost,values,norm_mul]
  by_cases z : coeff V P μ univ x m = 0
  · simp [z]
  have u := joint_extent V P μ dim row slack p q γ x inc uses nn diam m z
  have a := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left u hs)
  rw [← mul_assoc,mul_comm _ ‖power v m‖]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_mul_of_nonneg_left a (norm_nonneg _)).trans (SpatialLog.weighted h m))

end
end YMCS.JointMasks
