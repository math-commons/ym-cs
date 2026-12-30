import WSignalProfile
/-!
# Compactly supported integer plateaux on the transverse circle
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

def raw (a r y : ℕ) := min r (2*r - ((y-a) + (a-y)))
def ramp (a r : ℕ) (j : ZMod L.val) := (raw a r j.val : ℝ)/r

lemma raw_near {y : ℕ} (lo : a ≤ y+r) (hi : y ≤ a+r) : raw a r y = r := by
  unfold raw
  omega

lemma raw_far {y : ℕ} (h : y+2*r ≤ a ∨ a+2*r ≤ y) : raw a r y = 0 := by
  unfold raw
  omega

lemma radius {y : ℕ} (v : raw a r y ≠ 0) :
    y+2*r > a ∧ a+2*r > y := by
  unfold raw at v
  omega

include p in
lemma ramp_near (lo : a ≤ j.val+r) (hi : j.val ≤ a+r) : ramp (L:=L) a r j = 1 := by
  rw [ramp,raw_near lo hi,div_self (by positivity : (r:ℝ) ≠ 0)]

lemma ramp_far (h : j.val+2*r ≤ a ∨ a+2*r ≤ j.val) : ramp (L:=L) a r j = 0 := by
  simp [ramp,raw_far h]

include p in
lemma unit_ramp (a : ℕ) : 0 ≤ ramp (L:=L) a r j ∧ ramp (L:=L) a r j ≤ 1 := by
  have y : raw a r j.val ≤ r := min_le_left _ _
  rw [ramp]
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast y)⟩

#print axioms raw_near
#print axioms raw_far
#print axioms radius
#print axioms ramp_near
#print axioms ramp_far
#print axioms unit_ramp
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
