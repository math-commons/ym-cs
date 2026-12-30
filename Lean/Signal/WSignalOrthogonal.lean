import WSignalSides
/-!
# Diagonal readings for all trial translates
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
open PairSum

lemma read_trial (h : 4*a < L.val) (pos : 0 < w) (m : width w J ≤ a)
    (room : 3*a*p < L.val) (r s : Fin p) (x : Fourier.Point L)
    (small : ∀ j, (x j).val < w) :
    current (Panel.single (squareLoop (origin L a r.val + x) 0 1 a))
      (horizontal (profile (L:=L) a w J s.val)) =
        if r = s then (a:ℝ)*J else 0 := by
  have t := cabin m room r x small
  rw [read_profile _ _ _ (lower_signal pos room t s) (fun i _ => upper_signal h m t s i)]
  split <;> simp

#print axioms read_trial
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
