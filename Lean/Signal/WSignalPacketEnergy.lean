import WSignalPacket
/-!
# No cross terms in the discrete gradient of the stacked profile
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

lemma orthogonal_sq {f : ℕ → ℝ}
    (e : ∀ i ∈ range J, ∀ j ∈ range J, i ≠ j → f i * f j = 0) :
    (∑ j ∈ range J, f j)^2 = ∑ j ∈ range J, (f j)^2 := by
  rw [pow_two,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum,sum_eq_single_of_mem i hi (fun j hj h => e i hi j hj h.symm),pow_two]

include u m in
lemma packet_energy :
    (packet (L:=L) a w J (j+1) k - packet (L:=L) a w J j k)^2 =
    ∑ r ∈ range J, (jump (L:=L) a (width w r) j)^2 * (ramp (L:=L) a (width w r) k)^2 := by
  simp only [packet,← sum_sub_distrib,← sub_mul,jump,← mul_pow]
  apply orthogonal_sq
  intro i hi r hr n
  have h := disjoint_jumps (L:=L) j u m (mem_range.mp hi) (mem_range.mp hr) n
  unfold jump at h
  rw [mul_mul_mul_comm,h,zero_mul]

#print axioms orthogonal_sq
#print axioms packet_energy
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
