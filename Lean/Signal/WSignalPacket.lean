import WSignalScale
/-!
# Both plateaux of the two-dimensional logarithmic profile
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

def packet (a w J : ℕ) (j k : ZMod L.val) :=
  ∑ r ∈ range J, ramp (L:=L) a (width w r) j * ramp (L:=L) a (width w r) k

lemma packet_symm :
    packet (L:=L) a w J j k = packet (L:=L) a w J k j :=
  sum_congr rfl fun _ _ => mul_comm _ _

include p in
lemma crest (J : ℕ) (sj : a ≤ j.val) (tj : j.val ≤ a+w)
    (sk : a ≤ k.val) (tk : k.val ≤ a+w) :
    packet (L:=L) a w J j k = J := by
  have g (r : ℕ) := widen w r
  unfold packet
  have b (r : ℕ) : ramp (L:=L) a (width w r) j * ramp (L:=L) a (width w r) k = 1 := by
    have h := g r
    rw [ramp_near (L:=L) _ (p.trans_le (g r)) (by omega) (by omega),
      ramp_near (L:=L) _ (p.trans_le (g r)) (by omega) (by omega),one_mul]
  simp [b]

include m in
lemma trough (h : 2*a ≤ j.val) : packet (L:=L) a w J j k = 0 := by
  refine sum_eq_zero fun r hr => ?_
  have g := (wider w (mem_range.mp hr)).trans m
  rw [ramp_far (L:=L) _ (Or.inr (by omega)),zero_mul]

#print axioms packet_symm
#print axioms crest
#print axioms trough
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
