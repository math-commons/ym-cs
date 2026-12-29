import CoordinateFields
import SmallerRate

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

abbrev Fields (N : Shape) := AngleSlot N → OutputSeries N
variable {T : Fields M} {U : Fields (fine l M)} {d c D₀ : ℝ} {X : Displacement l M}
  {P : Background l M} {L : Lift l M}

def front (T : Fields M) (i : AngleSlot M) := half M i + (1/2:ℝ) • T i

def packed (X : Displacement l M) (T : Fields M) : Letter l M → OutputSeries M :=
  (1/4:ℝ) • Sum.elim (fun i => subst (X i) (front T)) ((1/2:ℝ) • front T)

def straight (l : ℕ+) (M : Shape) : Letter l M → OutputSeries M :=
  (1/4:ℝ) • Sum.elim (0 : Displacement l M) ((1/2:ℝ) • half M)

lemma raw_rows (l : ℕ+) (a : Rows (fineMark M) (fineMark M) hr c T) :
    Rows (rawMark l M) (rawMark l M) hr c T := by
  intro i
  exact (same_cost hr l i.1.1 (T i)).symm.trans_le (a i)

lemma front_bound (l : ℕ+) (a : Rows (fineMark M) (fineMark M) hr c T) (e : c ≤ 1) :
    Rows (rawMark l M) (rawMark l M) hr 1 (front T) := by
  intro i
  refine (addCost _ _ _).trans ?_
  rw [scaleCost,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith [half_bound hr l M i,raw_rows hr l a i]

lemma packed_shift (a : Rows (fineMark M) (fineMark M) hr c T) (e : c ≤ 1)
    (v : Rows loc (rawMark l M) hr d X) (i : Slot l M) :
    cost (w (rawMark l M) hr {loc i}) (subst (X i) (front T)) ≤ d := by
  have b := move (rawMark l M) hr (rawMark l M) hr {loc i} id
    (X i) (front T) (fun _ _ => le_rfl) (front_bound hr l a e)
  rw [Set.image_id] at b
  exact b.trans (v i)

end Conversion
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
