import WSignalJump
/-!
# Disjoint discrete derivatives for every doubled scale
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
variable {L : ℕ+} {a r b : ℕ} (j : ZMod L.val)
    (u : 4*a < L.val) (p : 0 < r) (m : 2*r ≤ a)

lemma jumps_differ (g : jump (L:=L) a r j ≠ 0) :
    raw a r (j+1).val ≠ raw a r j.val := by
  intro t
  apply g
  simp [jump,ramp,t]

include u m in
lemma active_band (g : jump (L:=L) a r j ≠ 0) :
    (a ≤ j.val + 2*r ∧ j.val ≤ a + 2*r) ∧
      (a ≤ (j+1).val + 2*r ∧ (j+1).val ≤ a + 2*r) := by
  have y := next_cut (L:=L) j
  have d := jumps_differ (L:=L) j g
  unfold raw at d
  omega

include u m in
lemma mutually_exclusive (e : 2*r ≤ b) :
    jump (L:=L) a r j * jump (L:=L) a b j = 0 := by
  by_cases g : jump (L:=L) a r j = 0
  · rw [g,zero_mul]
  obtain ⟨⟨s,t⟩,l,h⟩ := active_band (L:=L) j u m g
  rw [jump,jump,ramp,ramp,ramp,ramp,raw_near (a:=a) (r:=b) (y:=(j+1).val) (by omega) (by omega),
    raw_near (a:=a) (r:=b) (y:=j.val) (by omega) (by omega),sub_self,mul_zero]

#print axioms active_band
#print axioms mutually_exclusive
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
