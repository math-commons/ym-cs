import GermSerial
/-!
# The action of any aligned outgoing route on the physical chart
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
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open Chosen Charts
variable {P : Plan l 1} {k i n d m : ℕ} {δ t J ρ s p w q : ℝ} {ht : 0 < t}
    {C : Schur.Cov M} {A : Field M → ℝ} {G : Dens M} {I : Laws M}
    {X : ℕ → Record}

namespace Serial
variable {C₁ : Schur.Cov (fine l M)} {A₁ : Field (fine l M) → ℝ} {G₁ : Dens (fine l M)}
  {B : Branch l M β 1 A₁} {z : ℝ}

theorem push_germ (past : P.Has n (fine l M) β C₁ A₁ G₁) (B : Branch l M β 1 A₁) :
    ∀ {b : ℝ}, P.Has (n+1) M b C A G → b = β/l.val → A =ᶠ[𝓝 1] B.output := by
  intro b route e
  unfold Plan.Has at route
  cases route with
  | @next _ b' _ _ _ _ _ past' B' _ _ _ =>
    have be : b' = β := (div_left_inj' (by positivity : (l.val:ℝ) ≠ 0)).mp e
    subst b'
    have ag := unique past past' rfl
    have g := branch_same (Route.ends P.hr P.hw past').1 one_pos B' (rebase B ag)
    refine Filter.EventuallyEq.trans ?_ (same_price B ag)
    filter_upwards [g] with V hv
    exact congrArg (charge _ _ _ _ _ V) hv

theorem output_eq (past : P.Has n (fine l M) β C₁ A₁ G₁)
    (post : P.Has (n+1) M (β/l.val) C A G)
    {F : Dens M} {E : Branch l M β 1 (candidate n P.t β A₁ G₁)}
    (c : KernelAt P n G₁ F B E) (sz : 0 < z)
    (in₀ : ∀ {x : Space M}, ‖x‖ < z → Small P.q (lift x))
    {v : Space M} (hv : ‖v‖ < z) :
    candidate (n+1) P.t (β/l.val) B.output F (lift v) =
      candidate (n+1) P.t (β/l.val) A G (lift v) := by
  have u := P.core.disk post
  have w : Proxy P.core.rate.le P.L P.y (β/l.val) B.output
      (candidate (n+1) P.t (β/l.val) A G) :=
    ⟨u.disk,u.germ.trans (push_germ past B post rfl)⟩
  obtain ⟨E',c'⟩ := P.core.step (Route.ends P.hr P.hw past).1 B (P.core.disk past)
    w (fixed_pairs P.core past)
  have cont : Tendsto lift (𝓝 (0 : Space M)) (𝓝 1) := by
    simpa only [lift_zero] using (cont_lift.tendsto (0:Space M))
  have same := AtCore.agrees c (f := fun y => E'.center (lift y))
    sz in₀ (fun x hx => c'.analytic x (in₀ hx)) (cont.eventually c'.germ) hv
  rw [c.output _ (in₀ hv),c'.output _ (in₀ hv),Branch.output,Branch.output,same]

#print axioms push_germ
#print axioms output_eq
end Serial

end YMCS.Level.PureGuard
