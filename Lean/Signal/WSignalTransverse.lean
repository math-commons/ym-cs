import WSignalPacketEnergy
/-!
# The transverse energy grows only once per dyadic scale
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
variable {L : ℕ+} {a w r J : ℕ} (j k : ZMod L.val)
  (u : 4*a < L.val) (p : 0 < w) (m : width w J ≤ a)

def transverse (a w J : ℕ) (j k : ZMod L.val) :=
  (packet (L:=L) a w J (j+1) k - packet (L:=L) a w J j k)^2

include u m p in
lemma transverse_work :
    (∑ j, ∑ k, transverse (L:=L) a w J j k) ≤ 25 * J := by
  let d (r : ℕ) (j : ZMod L.val) := (jump (L:=L) a (width w r) j)^2
  let b (r : ℕ) (j : ZMod L.val) := (ramp (L:=L) a (width w r) j)^2
  have c (r : ℕ) (hr : r ∈ range J) : (∑ j, d r j) * (∑ j, b r j) ≤ 25 := by
    have t := (wider w (mem_range.mp hr)).trans m
    have g := p.trans_le (widen w r)
    refine (mul_le_mul (jump_sq u g t) (ramp_sq g L a)
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
    field_simp
    norm_num
  simp only [transverse,packet_energy (L:=L) _ _ u m]
  have h (j : ZMod L.val) :
      ∑ k, ∑ r ∈ range J, d r j*b r k = ∑ r ∈ range J, ∑ k, d r j*b r k := sum_comm
  change (∑ j, ∑ k, ∑ r ∈ range J, d r j*b r k) ≤ _
  simp_rw [h]
  rw [sum_comm]
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  exact (sum_le_sum c).trans_eq (by simp [mul_comm])

#print axioms transverse_work
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
