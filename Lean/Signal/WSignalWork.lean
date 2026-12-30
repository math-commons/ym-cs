import WSignalStripCost
/-!
# Linear energy per dyadic shell for a longitudinal Wilson trial
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace
namespace Signal
variable {L : ℕ+} {a w J p : ℕ} (u : 4*a < L.val) (pos : 0 < w)
  (m : width w J ≤ a) (room : 3*a*p < L.val)
open YMCS.Marked.FiniteLevel.MixedUV.Axial LatticePaths

include u pos m in
theorem budget (r : ℕ) :
    work (profile (L:=L) a w J r) ≤ 100*a*J := by
  rw [work,volume L]
  refine (sum_le_sum fun x _ => strip_cost u pos m r x).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have v : (((univ.filter fun x : ZMod L.val => strip a r x.val).card):ℝ) ≤ 2*a := by
    exact_mod_cast strip_count r L a
  linarith only [mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α:=ℝ) J)]

#print axioms budget
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
