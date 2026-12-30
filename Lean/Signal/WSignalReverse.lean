import WSignalSegment
/-!
# Explicit circulation including both backward sides of the traced rectangle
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
open YMCS.Curvature.Block
open LatticePaths ColourPath
variable {N : Shape} (X : Fields N) (y : Site N) (j k : Axis) (a b : ℕ)


def negative (j : Axis) (a : ℕ) := List.replicate a (j,true)

lemma negative_ends : endAt (advance y j a) (negative j a) = y := by
  simp [endAt,advance,negative,Links.endAt,links,List.sum_replicate,Prediction.d]

lemma negative_sum : path X (advance y j a) (negative j a) = -segment X y j a := by
  induction a with
  | zero => simp [negative,path,segment]
  | succ a ih =>
    rw [show negative j (a+1) = (j,true)::negative j a from List.replicate_succ,
      path_cons,advance_succ,segment_succ]
    have e : endAt (Torus.step (advance y j a) j) [(j,true)] = advance y j a := by
      simp [endAt,Links.endAt,Torus.step,links]
    rw [e,ih]
    simp [directed,Torus.step]

lemma end_append (p q : List Dir) :
    endAt y (p++q) = endAt (endAt y p) q := Contour.endpoint _ _ _ _

lemma rectangle_current :
    current (Panel.single (rectangle y j k a b)) X =
    segment X y j a + segment X (advance y j a) k b -
      segment X (advance y k b) j a - segment X y k b := by
  rw [path_current]
  change path X y (forward j a ++ forward k b ++ negative j a ++ negative k b) = _
  simp only [path_append,end_append,forward_sum,forward_ends]
  rw [advance_swap,negative_sum,negative_ends,negative_sum]
  ring

#print axioms negative_sum
#print axioms rectangle_current
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
