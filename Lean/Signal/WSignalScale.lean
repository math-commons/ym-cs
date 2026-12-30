import WSignalNorm
/-!
# Integer scale growth separates transverse ramp jumps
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
variable {L : ℕ+} {a w r s : ℕ} (j : ZMod L.val)
  (u : 4*a < L.val) (p : 0 < w)

def width (w r : ℕ) := w * 2^r

lemma wider (w : ℕ) (h : r < s) : 2 * width w r ≤ width w s := by
  rw [width,width,show 2*(w*2^r) = w*2^(r+1) by ring]
  exact Nat.mul_le_mul_left w (Nat.pow_le_pow_right (by decide) h)

lemma widen (w r : ℕ) : w ≤ width w r := by
  unfold width
  exact Nat.le_mul_of_pos_right w (by positivity)

include u in
lemma disjoint_jumps {J : ℕ} (m : width w J ≤ a)
    (h : r < J) (k : s < J) (n : r ≠ s) :
    jump (L:=L) a (width w r) j * jump (L:=L) a (width w s) j = 0 := by
  rcases lt_or_gt_of_ne n with b|b
  · exact mutually_exclusive (L:=L) j u ((wider _ h).trans m) (wider _ b)
  rw [mul_comm]
  exact mutually_exclusive (L:=L) j u ((wider _ k).trans m) (wider _ b)

#print axioms wider
#print axioms disjoint_jumps
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
