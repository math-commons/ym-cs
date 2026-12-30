import WSignalMotion
/-!
# The Wilson station decoder preserves every incoming link velocity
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

variable (t : ℝ)
lemma decode_zero : decode t (1:Field M) = 0 := by
  funext i
  simp [decode,Angular.angle,Angular.get_one,Angular.undo_zero]

lemma lift_back (p : 0 < t) :
    ∀ᶠ Y in 𝓝 (1:Field M), expPoint t (decode t Y) = Y := by
  have h : ∀ᶠ Y in 𝓝 (1:Field M), ∀ i, Angular.put (Angular.angle (Y i)) = Y i :=
    eventually_all.mpr fun i => (show Tendsto
      (fun Y : Field M => Y i) (𝓝 1) (𝓝 1) from (continuous_apply i).tendsto _).eventually
      Angular.angle_put
  filter_upwards [h] with Y g
  funext i
  change Angular.put (atField (t/2) (decode t Y) i) = _
  have a : atField (t/2) (decode t Y) i = Angular.angle (Y i) := by
    funext j
    change t/2 * ((t/2)⁻¹ * _) = _
    rw [mul_inv_cancel_left₀ (by positivity : t/2 ≠ 0)]
  rw [a,g]

include h in
lemma scaled_decode (p : 0 < t) (i : AngleSlot M) :
    HasDerivAt (fun s => ((t/2) • decode t (U s)) i) (asSpace x i.1 i.2) 0 := by
  have u (s : ℝ) : ((t/2) • decode t (U s)) i = Angular.angle (U s i.1) i.2 := by
    change t/2 * ((t/2)⁻¹ * _) = _
    rw [mul_inv_cancel_left₀ (by positivity : t/2 ≠ 0)]
  simp_rw [u]
  exact hasDerivAt_pi.mp (angle_jet h i.1) i.2

#print axioms decode_zero
#print axioms lift_back
#print axioms scaled_decode
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
