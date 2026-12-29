import BranchAgreement
import ReplaceBranch
import ContinuedStationary
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {α : ℝ} {hr : 0 ≤ α}
  {X : Slot l M → OutputSeries M}

variable (c : ScoreRows.Chart B hr σ b t X) (pos : 0 < σ*b) (tp : 0 < t)
def extended (e : ScoreRows.Chart B hr σ b t X) (a : 0 < σ*b*t) :=
  replace (chart_agrees e a)

theorem read_extended (p : 0 < σ*b*t) (a : Space M) :
    selected (extended c p) a = continued X (σ*b) t a := by
  change rawCoord _ _ (choose _ _ _ (lift a)) = _
  rw [choose,inverse_coords,raw_coords]

theorem extended_at (p : 0 < σ*b*t) {V : Field M}
    (h : ‖Vacuum.coord V‖ < σ*b*t) (d : ContinuousAt Vacuum.coord V) :
    ContinuousAt (extended c p).center V :=
  cont_lift.continuousAt.comp ((regular_fill _).continuousAt.comp
    ((continued_regular _ p h (X := X)).continuousAt.comp d))

theorem extended_seen (p : 0 < σ*b*t) {a : Space M} (d : ‖a‖ < σ*b*t) :
    ContDiffAt ℝ ω (selected (extended c p)) a := by
  rw [funext (read_extended c p)]
  exact continued_regular _ p d

include c pos tp in
lemma size_extended  {V : Field M} (h : ‖Vacuum.coord V‖ < σ*b*t)
    (r₀ : σ*b/2 < r) :
    ‖fill (continued X (σ*b) t (Vacuum.coord V))‖ < r := by
  exact (fill_box ((half_pos pos).trans r₀)).mpr fun i j =>
    lt_of_le_of_lt (bounded c pos tp h i j) r₀

end
end YMCS.Torus.Vacuum.Slice.Continuation
