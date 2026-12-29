import LevelTailCharge
/-!
# A weighted cubic upper bound uniform in the radial interpolation parameter
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
variable {δ b t s J η : ℝ} {i : Axis} {o x : Site M} {e : Site M × Axis}
variable {T : OutputSeries M} {u v : Config M} {m : AngleSlot M →₀ ℕ}
variable {ι : Type} {f g : ι → ℂ}
namespace Higher
theorem Change.term (z : Change u v o a b ε) (ha : 0 < a) (hb : 0 ≤ b) (he : 0 ≤ ε)
    (h : 0 < t) (sm : t ≤ 1) (x : Site M) (T : OutputSeries M) (m : AngleSlot M →₀ ℕ) :
    ‖comb t (piece T m u v)‖ ≤ 28*t^2*ε*b*exp (-(a/2)*dist (locate x) (locate o)) *
      ((w (fineMark M) ha.le {locate x}).val m * ‖entry m T‖) := by
  have e := SpatialCost.pos (w (fineMark M) ha.le {locate x}) m
  by_cases y : Hol.mon T m u = Hol.mon T m v
  · rw [piece_eq,y,sub_self,smul_zero,norm_zero]
    positivity
  obtain ⟨j,hj,h₀⟩ : ∃ j ∈ m.support, j.1.1 = o := by
    by_contra! h₁
    apply y
    refine congrArg (entry m T * ·) (prod_congr rfl fun i hi => ?_)
    exact z.off _ (h₁ _ (mem_sigma.mp (show i ∈ m.support.sigma _ from hi)).1)
  have p := piece_bound (T:=T) h sm he z.left z.right z.vary
    (z.first.bound ha hb x hj h₀) (z.second.bound ha hb x hj h₀)
  unfold chargeAt at p
  rw [Real.sq_sqrt (by positivity)] at p
  exact p.trans_eq (by ring)

#print axioms Change.term

end Higher

end YMCS.Level.PureGuard
