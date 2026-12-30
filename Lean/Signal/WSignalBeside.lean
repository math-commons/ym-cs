import WSignalBase
/-!
# Coordinate increments and unique strip ownership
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
variable {L : ℕ+} {a w J p : ℕ} (u : 4*a < L.val) (pos : 0 < w)
  (m : width w J ≤ a) (room : 3*a*p < L.val)
open YMCS.Marked.FiniteLevel.MixedUV.Axial LatticePaths

lemma beside {N : Shape} (y : Site N) (j : Axis) (b : ℕ) :
    advance y j b j = y j + b := by
  rw [advance,Prediction.d,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,nsmul_eq_mul,mul_one]

lemma beside_val {N : Shape} (y : Site N) (j : Axis) (b : ℕ)
    (h : (y j).val + b < (N j).val) :
    (advance y j b j).val = (y j).val + b := by
  rw [beside,add_comm (y j),offset_val _ (by omega),Nat.add_comm]

lemma transverse_same {N : Shape} (y : Site N) {j k : Axis} (b : ℕ) (h : k ≠ j) :
    advance y j b k = y k := by
  rw [advance,Prediction.d,Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne h,smul_zero,add_zero]

lemma exclusive {r s : ℕ} (x : ℕ) (u : strip a r x) (v : strip a s x) : r = s := by
  rcases u with ⟨l,h⟩
  rcases v with ⟨i,j⟩
  rcases lt_trichotomy r s with e|e|e
  · have t := Nat.mul_le_mul_left (3*a) e
    change 3*a*(r+1) ≤ _ at t
    rw [Nat.mul_succ] at t
    omega
  · exact e
  have t := Nat.mul_le_mul_left (3*a) e
  change 3*a*(s+1) ≤ _ at t
  rw [Nat.mul_succ] at t
  omega

#print axioms beside
#print axioms beside_val
#print axioms transverse_same
#print axioms exclusive
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
