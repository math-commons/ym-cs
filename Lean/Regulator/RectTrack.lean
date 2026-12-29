import RectNext
import TiltFactors
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover
open YMCS.SignedCover.TiltDisk
variable {N : Shape} {t b c β ε δ γ η cost r : ℝ} {ξ : ℂ}
  {J : Laws M} {J' : Laws N} {f : Field M → ℂ} {g : Field N → ℂ} {a₀ : Rect M N}
  {m₀ : ℕ}

/-- The phase is the same on the whole angular patch, and the
logarithmic error is measured on the upper box. -/
def Track (a₀ : Rect M N) (t c : ℝ) (f : Field M → ℂ) (g : Field N → ℂ)
    (ξ : ℂ) (cost : ℝ) :=
  ∃ E : AngleBox M c → ℂ, Continuous E ∧ ∀ u : AngleBox M c,
    ‖E u‖ ≤ cost ∧
    (f (expPoint t u.val))^a₀.degree = g (a₀.copy (expPoint t u.val))*ξ*Complex.exp (E u)

lemma Track.atAngle (y : Track a₀ t c f g ξ cost) (u : AngleSlot M → ℝ) (h : ‖u‖ ≤ c) :
    Near ξ cost ((f (expPoint t u))^a₀.degree) (g (a₀.copy (expPoint t u))) := by
  obtain ⟨E,_,w⟩ := y
  exact ⟨_,w ⟨u,h⟩⟩

lemma logged_orbit (h : Slice.Admitted f) (k : Slice.Admitted g)
    {U V : Field M} (e : Equivalent U V) {z : ℂ}
    (q : (f V)^a₀.degree = g (a₀.copy V)*ξ*Complex.exp z) :
    (f U)^a₀.degree = g (a₀.copy U)*ξ*Complex.exp z := by
  obtain ⟨r,hr⟩ := e
  have d : a₀.copy (rotate r U) = rotate (r ∘ a₀.project) (a₀.copy U) := by
    funext i
    simp only [Rect.copy,rotate,a₀.step,Function.comp_apply]
  rwa [hr,d,h.inv,k.inv] at q

def GoodLaw (a₀ : Rect M N) (t c cost : ℝ) (J : Laws M) (J' : Laws N) :=
  ∀ j : LawIndex, ∃ ξ : ℂ, ‖ξ‖ = 1 ∧
    Track a₀ t c (component J j) (component J' j) ξ cost


end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
