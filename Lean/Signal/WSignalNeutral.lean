import WSignalFlat
import SchurBareMetric
/-!
# Actual rectangular currents descend to the Schur quotient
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

lemma induced_flat (u : 0 < β₀)
    (e : Same (q l τ 0 (Torus.cube L) β₀) X Y) : Flat (X - Y) := by
  have s : Fourier.flat (L:=L) (X-Y) := by
    apply Fourier.unique_modulo
    intro A
    have m := e A
    rw [q,code,bare_metric u.le,bare_metric u.le] at m
    exact mul_left_cancel₀ u.ne' m
  intro x i j
  have g := s 0 x i j
  rw [Fourier.face] at g
  exact (sub_eq_zero.mp g |>.symm |> eq_sub_iff_add_eq.mp).symm.trans (add_comm _ _)

theorem rectangle_neutral (u : 0 < β₀)
    (e : Same (q l τ 0 (Torus.cube L) β₀) X Y) :
    current (Panel.single (rectangle y j k a b)) X =
      current (Panel.single (rectangle y j k a b)) Y := by
  rw [← sub_eq_zero,← map_sub]
  exact flat_rectangle _ _ _ _ _ _ (induced_flat u e)

#print axioms induced_flat
#print axioms rectangle_neutral
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
