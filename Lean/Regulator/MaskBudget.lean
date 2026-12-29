import MaskItem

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

include dim row slack hs in
theorem joint_budget (x : ι)
    (inc : ∀ a, ∀ j ∈ V.S a, p j ∈ L a)
    (uses : ∀ a, ∀ j ∈ (γ a).support, q j ∈ L a)
    (nn : ∀ a, 0 ≤ D a) (diam : ∀ a, ∀ y ∈ L a, ∀ z ∈ L a, dist y z ≤ D a)
    (h : ∀ a, ‖v a‖ * Real.exp (σ * D a) ≤ 1) :
    ∑ T, cost (w q hs (frame p x T)) (joint V P μ γ v x T) ≤ (P.t/P.u)^2 := by
  obtain ⟨b,e,f⟩ := coefficients V P μ dim row slack (mem_univ x)
  have s : Summable (values V P μ v x) := (f _ (plain hs nn h)).2.2.summable
  have y : Summable (item V P μ γ v x) := s.norm.of_norm_bounded (fun m => (norm_atom _ _).le)
  have u := item_budget V P μ dim row slack p q γ hs x inc uses nn diam h
  have a := split_budget (fun m : α →₀ ℕ => sites V.S m.support) (item V P μ γ v x)
    (fun T => w q hs (frame p x T)) _ y b (fun _ => norm_nonneg _) u
  exact a.trans e

end
end YMCS.JointMasks
