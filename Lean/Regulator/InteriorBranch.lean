import CriticalBox
import BranchDisk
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

def Interior (B : Branch l M β τ A) (q d : ℝ) :=
  ∀ V, Small q V → Small d (B.center V) ∧ Front V ∧ lift (Vacuum.coord V) = V ∧
    ContinuousAt Vacuum.coord V ∧ ContinuousAt B.center V ∧
    ContDiffAt ℝ ω (selected B) (Vacuum.coord V) ∧ Critical l M β τ A V (B.center V)

variable (c : ScoreRows.Chart B hr σ b t X) (pos : 0 < σ*b) (tp : 0 < t)
theorem interior (du : ∀ {N : Shape} {x : Space N}, ‖x‖ < r → Small d (lift x))
    (h : σ*b/2 < r) (test : ∀ V : Field M, Small q V → Front V ∧
      ‖Vacuum.coord V‖ < σ*b*t ∧ lift (Vacuum.coord V) = V ∧ ContinuousAt Vacuum.coord V) :
    Interior (extended c (mul_pos pos tp)) q d := by
  intro V v
  obtain ⟨f,a,b₀,k⟩ := test V v
  have p := mul_pos pos tp
  refine ⟨du (size_extended c pos tp a h), f,b₀,k,extended_at c p a k,extended_seen c p a,
    raw_tree_point _,?_⟩
  change grad _ _ _ _ _ (_, rawCoord _ _ (rawPoint _)) = _
  rw [raw_coords]
  exact solves c pos tp a

lemma interior_mono (s : Interior B q d) {u v : ℝ} (a : u ≤ q) (k : d ≤ v) :
    Interior B u v := fun V f =>
  ⟨small_mono (s V (small_mono f a)).1 k,(s V (small_mono f a)).2⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
