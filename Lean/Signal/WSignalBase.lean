import WSignalWork
/-!
# Translated basepoints lie inside their own disjoint trial strips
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

def origin (L : ℕ+) (a r : ℕ) : Fourier.Point L := place L (↑(3*a*r:ℕ)) a a

structure Cabin (a w r : ℕ) (y : Fourier.Point L) : Prop where
  fst : 3*a*r ≤ (y 0).val ∧ (y 0).val < 3*a*r+a
  snd : a ≤ (y 1).val ∧ (y 1).val < a+w
  trd : a ≤ (y 2).val ∧ (y 2).val < a+w

lemma offset_val {x n : ℕ} (y : ZMod n) (h : x + y.val < n) :
    ((x:ZMod n)+y).val = x + y.val := by
  have k := ZMod.val_natCast_of_lt (show x < n by omega)
  rw [ZMod.val_add_of_lt (by rwa [k]),k]

lemma fits (r : Fin p) : 3*a*r.val + 3*a ≤ 3*a*p := by
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ r.isLt

include m room in
lemma cabin (r : Fin p) (x : Fourier.Point L)
    (h : ∀ j, (x j).val < w) :
    Cabin (L:=L) a w r.val (origin L a r.val + x) := by
  have wh := (widen w J).trans m
  have t := fits (a:=a) r
  have t₀ : (x 0).val < w := h 0
  have t₁ : (x 1).val < w := h 1
  have t₂ : (x 2).val < w := h 2
  constructor
  · change 3*a*r.val ≤ ((↑(3*a*r.val:ℕ):ZMod (Torus.cube L 0).val)+x 0).val ∧
      ((↑(3*a*r.val:ℕ):ZMod (Torus.cube L 0).val)+x 0).val < 3*a*r.val+a
    rw [offset_val _ (by change _ < L.val; omega)]
    omega
  · change a ≤ ((a:ZMod (Torus.cube L 1).val)+x 1).val ∧ ((a:ZMod (Torus.cube L 1).val)+x 1).val < a+w
    rw [offset_val _ (by change _ < L.val; omega)]
    omega
  change a ≤ ((a:ZMod (Torus.cube L 2).val)+x 2).val ∧ ((a:ZMod (Torus.cube L 2).val)+x 2).val < a+w
  rw [offset_val _ (by change _ < L.val; omega)]
  omega

#print axioms cabin
#print axioms fits
#print axioms offset_val
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
