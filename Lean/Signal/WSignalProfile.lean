import WSignalWire
/-!
# Square readout from the two horizontal plateaux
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
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open LatticePaths
variable {L : ℕ+} {l : ℕ+} {τ β₀ : ℝ}
    {X Y : Fields (Torus.cube L)} (y : Site (Torus.cube L)) (j k : Axis) (a b : ℕ)

variable (f : Fourier.Point L → ℝ)

lemma horizontal_segment :
    segment (horizontal f) y 0 a = ∑ i ∈ range a, f (advance y 0 i) := by
  simp [segment,horizontal]

lemma upright_segment : segment (horizontal f) y 1 b = 0 := by
  simp [segment,horizontal]

lemma read_profile {T : ℝ}
    (p : ∀ i < a, f (advance y 0 i) = T)
    (q : ∀ i < a, f (advance (advance y 1 a) 0 i) = 0) :
    current (Panel.single (PairSum.squareLoop y 0 1 a)) (horizontal f) = a*T := by
  rw [PairSum.squareLoop,rectangle_current,upright_segment,upright_segment,horizontal_segment,
    horizontal_segment,sum_congr rfl (fun i hi => p i (mem_range.mp hi)),
    sum_eq_zero (fun i hi => q i (mem_range.mp hi))]
  simp

#print axioms horizontal_segment
#print axioms upright_segment
#print axioms read_profile
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
