import WSignalRamp
/-!
# The cyclic ramp jump bound includes the wraparound edge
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

def jump (a r : ℕ) (j : ZMod L.val) := ramp (L:=L) a r (j+1) - ramp (L:=L) a r j

lemma next_cut :
    (j+1).val = j.val+1 ∨ ((j+1).val=0 ∧ j.val+1=L.val) := by
  have q := j.val_lt
  rw [← ZMod.natCast_zmod_val j,← Nat.cast_succ,ZMod.val_natCast,ZMod.val_natCast_of_lt q]
  rcases (Nat.succ_le_of_lt q).eq_or_lt with y|y
  · exact Or.inr ⟨by rw [y,Nat.mod_self],y⟩
  exact Or.inl (Nat.mod_eq_of_lt y)

include u m in
lemma raw_step :
    raw a r (j+1).val ≤ raw a r j.val + 1 ∧ raw a r j.val ≤ raw a r (j+1).val + 1 := by
  have y := next_cut (L:=L) j
  unfold raw
  omega

include p u m in
lemma jump_bound : |jump (L:=L) a r j| ≤ 1/r := by
  obtain ⟨h,k⟩ := raw_step (L:=L) j u m
  rw [jump,ramp,ramp,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < r)]
  refine div_le_div_of_nonneg_right (abs_sub_le_iff.mpr ⟨?_,?_⟩) (by positivity)
  · exact sub_le_iff_le_add'.mpr (by exact_mod_cast h)
  exact sub_le_iff_le_add'.mpr (by exact_mod_cast k)

#print axioms next_cut
#print axioms raw_step
#print axioms jump_bound
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
