import WSignalTransverse
import WSignalPlace
/-!
# The trial field on disjoint horizontal strips of the cubic torus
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
variable {L : ℕ+} {a w J : ℕ} (j k : ZMod L.val)
  (u : 4*a < L.val) (p : 0 < w) (m : width w J ≤ a)

open YMCS.Marked.FiniteLevel.MixedUV.Axial
variable (r : ℕ)

def strip (a r : ℕ) (x : ℕ) := 3*a*r ≤ x ∧ x < 3*a*r+2*a

def profile (a w J r : ℕ) (x : Fourier.Point L) :=
  if strip a r (x 0).val then packet (L:=L) a w J (x 1) (x 2) else 0

lemma profile_place (x : ZMod L.val) :
    profile a w J r (place L x j k) =
    if strip a r x.val then packet (L:=L) a w J j k else 0 := rfl

lemma across_strip (x : ZMod L.val) :
    diff (profile a w J r) (place L x j k) 1 =
    if strip a r x.val then packet (L:=L) a w J (j+1) k - packet (L:=L) a w J j k else 0 := by
  have z : Torus.step (place L x j k) 1 = place L x (j+1) k := by
    funext i
    rw [Torus.step,Pi.add_apply]
    fin_cases i
    · rw [Pi.single_eq_of_ne (by decide), add_zero];rfl
    · change j + (Pi.single 1 (1 : ZMod L.val) : Axis → ZMod L.val) 1 = j + 1
      rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (by decide), add_zero];rfl
  rw [diff,z,profile_place,profile_place]
  split <;> simp

lemma through_strip (x : ZMod L.val) :
    diff (profile a w J r) (place L x j k) 2 =
    if strip a r x.val then packet (L:=L) a w J (k+1) j - packet (L:=L) a w J k j else 0 := by
  have z : Torus.step (place L x j k) 2 = place L x j (k+1) := by
    funext i
    rw [Torus.step,Pi.add_apply]
    fin_cases i
    · rw [Pi.single_eq_of_ne (by decide), add_zero];rfl
    · rw [Pi.single_eq_of_ne (by decide), add_zero];rfl
    · change k + (Pi.single 2 (1 : ZMod L.val) : Axis → ZMod L.val) 2 = k + 1
      rw [Pi.single_eq_same]
  rw [diff,z,profile_place,profile_place]
  split
  · rw [packet_symm (L:=L) j (k+1),packet_symm (L:=L) j k]
  simp

#print axioms across_strip
#print axioms through_strip
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
