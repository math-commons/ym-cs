import RectPeriod
import RectInitial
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
variable {N : Shape} {δ t b c μ η γ ξ B K r σ β : ℝ} {s : Rect M N} {m : ℕ}
variable {C Z L : ℝ}

lemma launch (budget : FoldBudget l k t c η γ D K μ) (pc : 0 < c) :
    Launch k t c (4*bill k) decayRate := by
  intro M N a m h u β
  have p : Close Forest.Repeated.width (1:Field M) := by
    have g := small_entry (M := M) budget (u := 0) (by simpa using pc.le)
    rwa [Continuation.exp_zero] at g
  refine ⟨?_,?_,fun z => turns_bare z k β t c,?_⟩
  · exact Eventually.of_forall fun U => by simp only [a.energy]; ring
  · intro z
    exact Eventually.of_forall fun U => by simp only [z.roll_energy]
  intro j
  have z : Continuous (expPoint (M := M) t) :=
    continuous_iff_continuousAt.mpr (fun u => limit_fields (exp_at t u))
  obtain ⟨ξ,x,e⟩ := a.bare_track h u p k β j
    (U₁ := fun v : AngleBox M c => expPoint t v.val) (z.comp continuous_subtype_val)
    (fun v => small_entry budget v.property)
  rw [← detCost_value]
  exact ⟨ξ,x,e⟩

theorem scalar (hl : 16 ≤ l.val) (ht : 0 < τ)
    (budget : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ) :
    ScalarCover p (p.dataAt γ D) :=
  period hl ht budget decayRate_pos
    (launch budget p.room.live)


end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
