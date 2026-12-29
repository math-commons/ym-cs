import ContinuedStationary
import CriticalFrame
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
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

variable (c : ScoreRows.Chart B hr σ b t X) (pos : 0 < σ*b) (tp : 0 < t)

def Critical (l : ℕ+) (M : Shape) (β τ : ℝ) (A : Field (fine l M) → ℝ)
    (V : Field M) (U : Field (fine l M)) :=
  OnTree l M U ∧ grad l M β τ A (Vacuum.coord V,rawCoord l M U) = 0

include c pos tp in
theorem unique_box {V : Field M} (h : ‖Vacuum.coord V‖ < σ*b*t)
    {U : Field (fine l M)} (j : Front U)
    (y : ‖Vacuum.coord U‖ < σ*b/2) (e : Critical l M β τ A V U) :
    U = rawPoint (continued X (σ*b) t (Vacuum.coord V)) := by
  have k : ‖fill (rawCoord l M U)‖ < σ*b/2 := by rwa [return_tree e.1]
  have z := (fill_box (half_pos pos)).mp k
  rw [← unique c pos tp h (fun i l => (z i l).le) e.2,from_front j e.1]

theorem critical_pair {V : Field M} {U : Field (fine l M)}
    (p : 0 < d) (g : Frames M) (hV : lift (Vacuum.coord V) = V)
    (hv : lift (Vacuum.coord (rotate g V)) = rotate g V)
    (f : Front U) (n : Front (rotate (expand l M g) U)) (u : Small d U)
    (w : Small d (rotate (expand l M g) U))
    (old : Matches A d) (e : Critical l M β τ A V U) :
    Critical l M β τ A (rotate g V) (rotate (expand l M g) U) := by
  have j : rawPoint (rawCoord l M U) = U := from_front f e.1
  have a : movedFrame g (rawCoord l M U) = rotate (expand l M g) U := by rw [movedFrame,j]
  have y := rotate_critical p g (a := Vacuum.coord V) (c := Vacuum.coord (rotate g V))
    (x := rawCoord l M U) (by rw [hV,hv]) (by rwa [a]) (by rwa [j]) (by rwa [a]) old e.2
  rw [frameMap,a] at y
  exact ⟨rotate_tree e.1 _,y⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
