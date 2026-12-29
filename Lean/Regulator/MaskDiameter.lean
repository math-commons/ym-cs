import MaskTerms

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

def frame (x : ι) (T : Finset ι) : Set Y := insert (p x) (p '' (T : Set ι))

include dim row slack in
theorem joint_extent (x : ι)
    (inc : ∀ a, ∀ j ∈ V.S a, p j ∈ L a)
    (uses : ∀ a, ∀ j ∈ (γ a).support, q j ∈ L a)
    (nn : ∀ a, 0 ≤ D a) (diam : ∀ a, ∀ y ∈ L a, ∀ z ∈ L a, dist y z ≤ D a)
    (m : α →₀ ℕ) (nz : coeff V P μ univ x m ≠ 0) :
    Metric.diam (frame p x (sites V.S m.support) ∪
      q '' ((Background.total γ m).support : Set J)) ≤ OccurrenceRange.length D m := by
  have s : frame p x (sites V.S m.support) ∪ q '' ((Background.total γ m).support : Set J) ⊆
      (insert (p x) (sites L m.support) : Finset Y) := by
    intro z h
    rcases h with (rfl|⟨j,hj,rfl⟩)|⟨j,hj,rfl⟩
    · exact mem_insert_self _ _
    · obtain ⟨a,ha,h⟩ := mem_sites.mp hj
      exact mem_insert_of_mem (term_sub L ha (inc a _ h))
    obtain ⟨a,ha,h⟩ := Background.present γ m j hj
    exact mem_insert_of_mem (term_sub L ha (uses a _ h))
  refine Metric.diam_le_of_forall_dist_le
    (sum_nonneg fun a _ => mul_nonneg (Nat.cast_nonneg _) (nn a)) ?_
  intro y hy z hz
  exact OccurrenceRange.diameter V P μ dim row slack (mem_univ _) inc nn diam nz (s hy) (s hz)

end
end YMCS.JointMasks
