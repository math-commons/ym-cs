import RouteCore
import CenterReadback
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {a₁ : ℝ} {hr : 0 ≤ a₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}


/-- A real disk inside the link patch suffices to identify a small
solution of the implicit equations with any analytic core on that patch. -/
theorem AtCore.agrees (c : AtCore B P Q E q m H r D)
    {f : Space M → Field (fine l M)} {s : ℝ} (a : 0 < s)
    (inside : ∀ {x : Space M}, ‖x‖ < s → Small q (lift x))
    (g : ∀ x : Space M, ‖x‖ < s → FieldAt f x)
    (same : ∀ᶠ x in 𝓝 (0 : Space M), f x = B.center (lift x))
    {x : Space M} (k : ‖x‖ < s) : E.center (lift x) = f x := by
  have t₀ : Tendsto lift (𝓝 (0 : Space M)) (𝓝 1) := by
    simpa only [lift_zero] using (cont_lift.tendsto (0:Space M))
  funext e
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  refine continue_real (u := fun y => (E.center (lift y) e).val i j)
    (v := fun y => (f y e).val i j) a (fun y h => c.analytic y (inside h) e i j)
    (fun y h => g y h e i j) ?_ k
  filter_upwards [same,t₀.eventually c.germ] with z p₀ p₁
  rw [p₀,p₁]

lemma raw_agrees (e : P =ᶠ[𝓝 1] A)
    (a : ScoreRows.Chart (rebase B e) hr σ b t X)
    (p : 0 < σ*b*t) :
    ∀ᶠ x in 𝓝 (0 : Space M), rawPoint (continued X (σ*b) t x) = B.center (lift x) := by
  have u₀ : Tendsto lift (𝓝 (0 : Space M)) (𝓝 1) := by
    simpa only [lift_zero] using (cont_lift.tendsto (0:Space M))
  filter_upwards [u₀.eventually (chart_agrees a p)] with y k
  change rawPoint (continued X (σ*b) t (Vacuum.coord (lift y))) = B.center (lift y) at k
  rwa [inverse_coords] at k

end
end YMCS.Torus.Vacuum.Slice.Continuation
