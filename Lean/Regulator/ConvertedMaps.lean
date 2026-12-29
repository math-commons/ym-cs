import CanonicalRows
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

namespace Conversion
open Angular
variable (φ : Angular.R → Angular.R) (j : Axis)

variable {T : Fields M} {U : Fields (fine l M)} {d c D₀ : ℝ} {X : Displacement l M}
  {P : Background l M} {L : Lift l M}

abbrev Transition (l : ℕ+) (M : Shape) := AngleSlot (fine l M) → OutputSeries M

theorem use_edge (s : ℝ) (hs : 0 < s) (le : s ≤ r)
    {F : Transition l M} (b : close hr d F) (i) : cost (atEdge l hs i) (F i) ≤ d := by
  let f (t : ℝ) := cost (w (fun j : AngleSlot M =>
    resize t (locate (Cells.start l j.1.1))) hs.le {resize t (locate i.1.1)}) (F i)
  change f (ratio l) ≤ d
  rw [show ratio l = 1/l.val by rw [one_div]; rfl]
  exact reduce_rate hr hs.le le b i

theorem make (s : ℝ) (hs : 0 < s) (le : s ≤ r)
    {F G : Transition l M} (fl : close hr δ F) (ga : close hr 1 G)
    (near : close hr d (F-G)) (tiny : δ < 1) (q : 0 ≤ d) :
    ∃ S V : AnalyticHistory.Map (fine l M) M, S.rows = F ∧ V.rows = G ∧
      S.dest = parent l M ∧ V.dest = parent l M ∧
      CloseMaps hs (cellCost s l) (d/(1-δ)) S V := by
  let S : AnalyticHistory.Map (fine l M) M :=
    ⟨parent l M,F,fun i => (row_norm _ _ _ _ fl i).trans tiny.le⟩
  let V : AnalyticHistory.Map (fine l M) M := ⟨parent l M,G,row_norm _ _ _ _ ga⟩
  exact ⟨S,V,rfl,rfl,rfl,rfl,from_links l S V rfl rfl tiny q
    (use_edge hr s hs le fl) (use_edge hr s hs le ga)
    (use_edge hr s hs le near) le_rfl⟩

end Conversion
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
