import WSignalPath
/-!
# Explicit oriented edge sums along forward sides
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


def advance (y : Site N) (j : Axis) (a : ℕ) := y + a • (Prediction.d N j)
def segment (X : Fields N) (y : Site N) (j : Axis) (a : ℕ) :=
  ∑ r ∈ range a, X 0 (advance y j r) j

@[simp] lemma advance_zero : advance y j 0 = y := by simp [advance]
lemma advance_succ : advance y j (a+1) = Torus.step (advance y j a) j := by
  simp [advance,Prediction.d,Torus.step,add_assoc,add_mul]

lemma advance_swap : advance (advance y j a) k b = advance (advance y k b) j a := by
  simp only [advance,add_right_comm y (a • _) (b • _)]

lemma segment_succ : segment X y j (a+1) =
    segment X y j a + X 0 (advance y j a) j := sum_range_succ _ _

lemma forward_ends : endAt y (forward j a) = advance y j a := by
  rw [endAt,Links.endAt,forward_shift]
  rfl

lemma forward_sum : path X y (forward j a) = segment X y j a := by
  induction a with
  | zero => simp [forward,path,segment]
  | succ a ih =>
    rw [show forward j (a+1) = forward j a ++ [(j,false)] by
      simp [forward, List.replicate_succ'],path_append,ih,forward_ends,path_cons,segment_succ]
    simp [directed,path]

#print axioms advance_succ
#print axioms advance_swap
#print axioms forward_sum
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
