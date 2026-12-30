import WSignalAntipode
/-!
# Remote comparison at both midpoint displacements and the translated lag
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
open YMCS.Torus.Bridge YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
variable {θ : ℝ}
open YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
  YMCS.Torus.WilsonLoop.Time.Separation
variable {N : Shape} {f : Bump}
open YMCS.Torus.WilsonLoop.Profile YMCS.Marked YMCS.Torus.WilsonLoop.Marked.Ball.Selection
open PairSum LatticePaths
variable {a k L : ℕ} {β A B : ℝ} {Q : Site N → Site N → ℝ}
  (p : PairTest N β k a θ A B Q)

lemma pair_origin (v : Plane.Base N) (u : ℤ) :
    Selection.relative β k (squareLoop (Plane.join v u) 0 1 a)
      (squareLoop (0:Site N) 0 1 a) - 1 = Momentum.kernel N β k a u v := by
  rw [paired,from_pair]
  rfl

include p in
lemma far_center (g : θ^2*(N 2).val ≤ (((N 2).val/2:ℕ):ℝ)) (v : Plane.Base N) :
    ‖Momentum.kernel N β k a ((N 2).val/2) v‖ ≤ A^2/100 := by
  rw [← pair_origin]
  refine p.remote _ _ ((N 2).val/2) (by omega) ?_ g (Or.inl (by omega))
  change _ ≤ ((0:ZMod (N 2).val)-((((N 2).val:ℤ)/2:ℤ):ZMod (N 2).val)).valMinAbs.natAbs
  rw [show ((N 2).val:ℤ)/2 = ↑((N 2).val/2:ℕ) by omega,
    Int.cast_natCast,zero_sub,ZMod.natAbs_valMinAbs_neg,midway]

include p in
lemma far_side {v : Plane.Base N}
    (j : ℕ) (t : ℤ)
    (s : 2*j ≤ (N 2).val) (h : j ≤ (t:ZMod (N 2).val).valMinAbs.natAbs)
    (g : θ^2*(N 2).val ≤ (j:ℝ))
    (b : (N 2).val/8+a ≤ (-v.1).valMinAbs.natAbs) :
    ‖Momentum.kernel N β k a t v‖ ≤ A^2/100 := by
  rw [← pair_origin]
  refine p.remote _ _ _ s ?_ g (Or.inr ?_)
  · change _ ≤ ((0:ZMod (N 2).val)-(t:ZMod (N 2).val)).valMinAbs.natAbs
    rwa [zero_sub,ZMod.natAbs_valMinAbs_neg]
  change _ ≤ (0-v.1).valMinAbs.natAbs
  rwa [zero_sub]

#print axioms pair_origin
#print axioms far_center
#print axioms far_side
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
