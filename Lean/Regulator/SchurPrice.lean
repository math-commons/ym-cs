import ColumnSums
/-! Close the second derivative of the minimizing coordinates before
using the second derivative of the inverse. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

open Metric
variable {l : ℕ+} {M : Shape} {A : Field (fine l M) → ℝ}
    {D : Schur.Cov (fine l M)} (B : Branch l M β τ A)
variable {p : ℕ} {ρ δ K : ℝ}
open YMCS.Stationary YMCS.HighForm.Series Germ
open Assembly.Moving

namespace Susceptibility
open YMCS.Stationary.Reduced

open Continuation
open YMCS.Pointwise
variable {b r U V X : ℝ} {d : Prop}
variable {R G : ℝ}

open Real

theorem next_free (old : Solved τ (fine l M) β D A) (ht : 0 < τ)
    (hr : 0 < r) (a : 0 ≤ G) (b : 0 ≤ V) (s : Blocks False B (r+r) V)
    (g : Green False B r G) (i : Slot l M) :
    Jets True unit (freeValue B i) (through l r G V) := by
  have f (c : AngleSlot M) : Jets False unit
      (YMCS.Pointwise.slope (freeValue B i) (unit c)) (through l r G V) := by
    refine (path_price B old ht hr a b s g i c).mono ?_
    exact mul_le_of_le_one_right (through_pos _ hr a b)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) dist_nonneg))
  refine ⟨free_regular B old ht i,?_,fun c => (f c).value,fun _ u v => (f v).one u⟩
  rw [zero_free,norm_zero]
  exact through_pos _ hr a b

def entryPrice (l : ℕ+) (r G V : ℝ) := V + through l r (through l r G V) V

theorem entry_price (old : Solved τ (fine l M) β D A) (ht : 0 < τ)
    (ok : Solved τ M (β/l.val) (Schur.step l M τ D) B.output)
    (hr : 0 < r) (a : 0 ≤ G) (b : 0 ≤ V) (s : Blocks d B (r+r) V)
    (g : Green d B r G) (e c : AngleSlot M) :
    Jets d unit (entry B e c) (entryPrice l r G V * exp (-r * span c e)) := by
  let F (i : Slot l M) (u : Vars M) := ∑ j, inverseEntry B i j u * column B c j u
  have u := through_pos l hr a b
  have h (i : Slot l M) :
      Jets d unit (F i) (through l r G V*exp (-r*dist (rawMark l M c) (loc i))) := by
    rw [dist_comm]
    exact column_sum B hr a b s (loc i) c (g i)
  have k := column_sum B hr u b s (rawMark l M c) e h
  rw [dist_comm] at k
  have m := through_pos l hr u b
  refine ((s.direct e c).sub k).mono (V := entryPrice l r G V * exp (-r * span c e)) ?_ |>.congr ?_
  · rw [entryPrice,add_mul]
    have w := to_span l hr e c
    exact add_le_add (mul_le_mul_of_nonneg_left ((local_low hr e c).trans w) b)
      (mul_le_mul_of_nonneg_left w m)
  · filter_upwards [local_formula B old ht ok e c] with x eq
    rw [eq]
    exact congrArg (_ - ·) (sum_congr rfl fun i _ => mul_comm _ _)

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
