import WSignalPressure
/-!
# Exact terminal field dimension on every grid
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
variable (M : Shape)

lemma terminal_rank :
    Module.finrank ℝ (Fields M) = 9 * Fintype.card (Site M) := by
  simp [Fields,Axis,Module.finrank_pi_fintype]
  ring

#print axioms terminal_rank
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
