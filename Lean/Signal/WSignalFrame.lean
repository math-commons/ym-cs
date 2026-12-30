import WSignalDecode
/-!
# Derivative of the actual channel-dependent gauge rotation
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
open ScoreRows Propagation.Assembly
variable {M : Shape} {x : Fields M} {U : ℝ → Field M}
    (h : atIdentity U (vel (asSpace x)))

open YMCS.Descent Propagation.Assembly.Smoothing.MatrixData
variable {l : ℕ+} {t : ℝ} (P : Potential l M) (p : 0 < t)

def correction (x : Fields M) (y : Site (fine l M)) : Axis → ℝ :=
  YMCS.Descent.Chart.level P y (fun j => asSpace x j.1 j.2)

include p h in
lemma gauge_velocity (y : Site (fine l M)) :
    Jet (fun s => (fixedGauge P t (decode t (U s)) y).val)
      (Vacuum.algebra (correction P x y)) := by
  let a (s : ℝ) := YMCS.Descent.Chart.level P y ((t/2) • decode t (U s))
  have z : a 0 = 0 := by
    funext i
    simp [a,YMCS.Descent.Chart.level,Smoothing.MatrixData.pairing,zero_of_jet h,decode_zero]
  have d (i : Axis) : HasDerivAt (fun s => a s i) (correction P x y i) 0 := by
    exact HasDerivAt.fun_sum (u:=univ) (fun j _ => (scaled_decode h t p j).const_mul (P y i j))
  exact Prediction.normalize (line_direction z d) (trace_algebra (correction P x y))
    (fun _ => (1:SU).val)

#print axioms correction
#print axioms gauge_velocity
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
