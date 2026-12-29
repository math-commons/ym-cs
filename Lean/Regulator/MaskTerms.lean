import LogSupports

open Filter Finset Topology MeasureTheory
open scoped Classical
namespace YMCS.JointMasks
noncomputable section
open Vertices CountableRows Occurrence OccurrenceRange Masked RootSplit Activities
open AbsoluteSeries Evaluation SpatialCost RowSubstitution
variable {ι α E Y J : Type*} [Fintype ι] [LinearOrder ι]
    [PseudoMetricSpace Y] [DecidableEq Y] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [Countable α] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Input ι α E ℂ) (P : Parameters) (μ : Measure E) [μ.IsAddHaarMeasure]
    (dim : Module.finrank ℝ E = 3) (row : Row V P) (slack : P.t < P.u)
    (p : ι → Y) (q : J → Y) (γ : α → J →₀ ℕ)
    {L : α → Finset Y} {D : α → ℝ} {σ : ℝ} (hs : 0 ≤ σ)
    {v : α → ℂ}

/-- Separate Taylor series in the external field for every mask
coefficient. The support index only sees the high variables. -/
def item (v : α → ℂ) (x : ι) (m : α →₀ ℕ) : A (J →₀ ℕ) :=
  atom (Background.total γ m) (values V P μ v x m)

def joint (v : α → ℂ) (x : ι) (T : Finset ι) :=
  ∑' m, if T = sites V.S m.support then item V P μ γ v x m else 0

include dim row slack in
theorem builds (hv : ∀ a, ‖v a‖ ≤ 1) (x : ι) (T : Finset ι) :
    HasSum (fun m => if T = sites V.S m.support then item V P μ γ v x m else 0)
      (joint V P μ γ v x T) := by
  obtain ⟨_,_,f⟩ := coefficients V P μ dim row slack (mem_univ x)
  have s : Summable (values V P μ v x) := (f _ hv).2.2.summable
  refine (s.norm.of_norm_bounded ?_).hasSum
  intro m
  split
  · exact (norm_atom _ _).le
  simp

omit [Countable α] in
lemma decorate_bound (hv : ∀ a, ‖v a‖ ≤ 1) (u : J → ℂ) (hu : ∀ j, ‖u j‖ ≤ 1)
    (a : α) : ‖TaylorLog.decorate γ u v a‖ ≤ 1 :=
  (norm_mul_le _ _).trans (mul_le_one₀ ((character u hu).le _) (norm_nonneg _) (hv a))

include dim row slack in
theorem read_joint (hv : ∀ a, ‖v a‖ ≤ 1) (u : J → ℂ) (hu : ∀ j, ‖u j‖ ≤ 1)
    (x : ι) (T : Finset ι) :
    evaluate (character u hu) (joint V P μ γ v x T) =
      parts V P μ (TaylorLog.decorate γ u v) x T := by
  have a := (test (character u hu)).hasSum (builds V P μ dim row slack γ hv x T)
  obtain ⟨_,_,b⟩ := coefficients V P μ dim row slack (mem_univ x)
  refine a.unique ((pieces V (b _ (decorate_bound γ hv u hu)).2.2.summable T).congr_fun ?_)
  intro m
  split
  · rw [item,basis_eval]
    change power u (Background.total γ m) * (power v m * _) =
      power (fun i => power u (γ i) * v i) m * _
    rw [Background.evaluate γ u hu,mul_assoc]
  simp

end
end YMCS.JointMasks
