import WSignalConcrete
/-!
# All four signed comparisons hold on the support of the fixed bump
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

include e size s u in
lemma remote_gap (hx : f.price N x ≠ 0) (hy : f.price N y ≠ 0) :
    (N 2).val/8+a ≤ (-(x-y+halfSite N).1).valMinAbs.natAbs := by
  have b := up_to_eighth _ s (u N x hx).1
  have c := up_to_eighth _ s (u N y hy).1
  have g : 8*a ≤ (N 0).val := size.trans_eq (e 0).symm
  rw [show (N 2).val=(N 0).val from (e 2).trans (e 0).symm]
  exact antipode x.1 y.1 b c g

include p e size d s u g in
lemma matched (hx : f.price N x ≠ 0) (hy : f.price N y ≠ 0) :
    Match N β k a (i.val-j.val) A
      (Q (o+ground (N:=N) (θ:=θ) (i,x)) (o+ground (N:=N) (θ:=θ) (j,y))) x y := by
  obtain ⟨l,b⟩ := absolute_time d s i j
  have vg : θ^2*(N 2).val ≤ (((N 2).val/2:ℕ):ℝ) :=
    g.trans (by exact_mod_cast (show delay i j ≤ (N 2).val/2 by omega))
  exact ⟨concrete p d s o i j x y g,far_side p _ _ l b g
      (remote_gap e size s u x y hx hy),far_center p vg _,far_center p vg _⟩

#print axioms remote_gap
#print axioms matched
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
