import GramPhysical
import LevelChartsHistory
import DeckSpectrum
/-!
# Independence of action germs from stationary choices at every depth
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

theorem unique (z : P.Has n M β C A G) :
    ∀ {β' : ℝ} {C' : Schur.Cov M} {A' : Field M → ℝ} {G' : Dens M},
    P.Has n M β' C' A' G' → β' = β → A' =ᶠ[𝓝 1] A := by
  unfold Plan.Has at *
  induction z with
  | first M b v =>
    intro β' C' A' G' z' e
    cases z'
    subst β'
    exact .rfl
  | @next N b C A n G F prev B step ok price ih =>
    intro β' C' A' G' z' e
    cases z' with
    | @next _ b' _ A' _ _ _ prev' B' _ _ _ =>
      have be : b' = b := (div_left_inj' (by positivity : (l.val:ℝ) ≠ 0)).mp e
      subst b'
      have ag := ih prev' rfl
      let U := rebase B ag
      have g := branch_same (Route.ends P.hr P.hw prev').1 one_pos B' U
      refine Filter.EventuallyEq.trans ?_ (same_price B ag)
      filter_upwards [g] with V h
      exact congrArg (charge _ _ _ _ _ V) h

theorem local_unique (z : P.Has n M β C A G) {C' : Schur.Cov M}
    {A' : Field M → ℝ} {G' : Dens M} (z' : P.Has n M β C' A' G')
    {v : Space M} (sub : ‖v‖ < P.y) :
    candidate n P.t β A G (lift v) = candidate n P.t β A' G' (lift v) := by
  have pos := (Schur.history (tower_properties (data (Route.ends P.hr P.hw z).1).2.1).1).1
  have u := P.core.disk z'
  exact share_action P.core.width P.core.width pos (P.core.disk z)
    ⟨u.disk,u.germ.trans (unique z z' rfl)⟩ (lt_min sub sub)

#print axioms unique
#print axioms local_unique

end Serial

end YMCS.Level.PureGuard
