import WSignalCenter
/-!
# The direct lag uses the same signed orientation as the Schur mean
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

variable (e : ∀ c, (N c).val = L) (size : 8*a ≤ L) (d : 0 < θ) (s : θ < 1/4)
    (u : Support θ f) (o : Site N)
    (i j : Fin (Momentum.length (N 2).val θ)) (x y : Plane.Base N)
    (g : θ^2*(N 2).val ≤ (delay i j:ℝ))

include p d s g in
lemma concrete :
    ‖Momentum.kernel N β k a (i.val-j.val) (x-y) -
      ((3/2*(Q (o+ground (N:=N) (θ:=θ) (i,x)) (o+ground (N:=N) (θ:=θ) (j,y)))^2:ℝ):ℂ)‖
      ≤ A^2/100 := by
  obtain ⟨m,b⟩ := date_gap o i j x y d s
  have h := p.direct _ _ _ m b g
  rw [← base_diff o i j x y,← rebased_kernel _ _ _ (date_diff o i j x y),sub_sub]
  exact h

include d s in
lemma absolute_time :
    2*delay i j ≤ (N 2).val ∧
      delay i j ≤ (((i.val-j.val:ℤ):ZMod (N 2).val)).valMinAbs.natAbs := by
  obtain ⟨m,b⟩ := date_gap (0:Site N) i j 0 0 d s
  rw [← neg_sub,ZMod.natAbs_valMinAbs_neg,date_diff] at b
  exact ⟨m,b⟩

#print axioms concrete
#print axioms absolute_time
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
