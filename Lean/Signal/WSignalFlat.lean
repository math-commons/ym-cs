import WSignalReverse
/-!
# Neutrality by telescoping every plaquette in a rectangle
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


def Flat (X : Fields N) :=
  ∀ y j k, X 0 y j + X 0 (Torus.step y j) k = X 0 (Torus.step y k) j + X 0 y k

lemma advance_one : advance y j 1 = Torus.step y j := by rw [advance,one_smul];rfl
lemma shift_step :
    advance (Torus.step y k) j a = Torus.step (advance y j a) k := by
  rw [← advance_one,advance_swap,advance_one]

lemma flat_strip (h : Flat X) :
    segment X y j a + X 0 (advance y j a) k =
    segment X (Torus.step y k) j a + X 0 y k := by
  induction a with
  | zero => simp [segment]
  | succ a ih =>
    rw [segment_succ,segment_succ,advance_succ,shift_step]
    linarith only [ih,h (advance y j a) j k]

lemma flat_rectangle (h : Flat X) :
    current (Panel.single (rectangle y j k a b)) X = 0 := by
  rw [rectangle_current]
  induction b with
  | zero => simp [segment]
  | succ b ih =>
    rw [segment_succ,segment_succ,advance_succ,advance_swap]
    linarith only [ih,flat_strip X (advance y k b) j k a h]

#print axioms flat_strip
#print axioms flat_rectangle
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
