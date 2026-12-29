import TaylorLog
import AbsoluteComposition

namespace YMCS.OutputRow
open Finset Real Occurrence OccurrenceRange Masked RootSplit CountableRows Vertices
open MeasureTheory Activities RootError LocalRoot
open AbsoluteSeries Evaluation SpatialCost RowSubstitution
open scoped Classical
noncomputable section

variable {α J Y : Type*}

variable {ι E : Type*} [LinearOrder ι] [Fintype ι]
    [DecidableEq Y] [PseudoMetricSpace Y] [Finite Y] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [Countable α] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (V : Input ι α E ℂ) (P : Parameters) (μ : Measure E)
    [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3) (row : Row V P)
    (slack : P.t < P.u) (γ : α → J →₀ ℕ) {v v' : α → ℂ} {D : α → ℝ}
    {σ ν ε r : ℝ} {p : ι → Y} {L : α → Finset Y} {q : J → Y}

def term (x : ι) (v : α → ℂ) (m : α →₀ ℕ) :=
  atom (Background.total γ m) (piece V P μ x v m)

def output (v : α → ℂ) (x : ι) := ∑' m, term V P μ γ x v m

include dim row slack
theorem builds (hv : ∀ i, ‖v i‖ ≤ 1) (x : ι) :
    HasSum (term V P μ γ x v) (output V P μ γ v x) := by
  have g := (formula V P μ dim row slack v hv x).summable.norm
  exact (g.of_norm_bounded (fun m => (norm_atom _ _).le)).hasSum

theorem value (hv : ∀ i, ‖v i‖ ≤ 1) (x : ι) (u : J → ℂ) (hu : ∀ j, ‖u j‖ ≤ 1) :
    evaluate (character u hu) (output V P μ γ v x) =
      TaylorLog.value V P μ γ x u v := by
  have h := (test (character u hu)).hasSum (builds V P μ dim row slack γ hv x)
  refine h.unique ((TaylorLog.pieces V P μ dim row slack γ x u hu hv).congr_fun ?_)
  intro m
  exact basis_eval (character u hu) _ _

/-- The same completed rows work at all background values, simultaneously. -/
theorem identify (hv : ∀ i, ‖v i‖ ≤ 1) (u : J → ℂ) (hu : ∀ j, ‖u j‖ ≤ 1) :
    Complex.exp (∑ x, evaluate (character u hu) (output V P μ γ v x)) =
      actual V P μ univ (TaylorLog.decorate γ u v) := by
  simp_rw [value V P μ dim row slack γ hv]
  exact Masked.reconstruct V P μ dim row slack _ (fun i =>
    (norm_mul_le _ _).trans (mul_le_one₀ ((character u hu).le (γ i)) (norm_nonneg _) (hv i)))

omit dim row slack [Countable α] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
lemma atom_diff (m : J →₀ ℕ) (a b : ℂ) :
    atom m a - atom m b = atom m (a-b) := by
  rw [atom,atom,atom,← UniformSpace.Completion.coe_sub,AddMonoidAlgebra.single_sub]

end
end YMCS.OutputRow
