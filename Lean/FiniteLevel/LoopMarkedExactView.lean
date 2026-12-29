import LoopMarkedRetainPrice
/-!
# Exact chart equality between the prescribed stationary field and the direct interval view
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
open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open Stable

open YMCS.Descent YMCS.Descent.First YMCS.Descent.Stokes
open YMCS.Torus.Vacuum.Slice.ScoreRows
open Assembly.Smoothing Assembly.Smoothing.MatrixData
open YMCS.SeriesGradient
open YMCS.Marked.XJ.Match.Compatible
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
variable {l : ℕ+} {M N : Shape} {τ β t ξ Z μ₁ H₁ : ℝ} {k : ℤ}

open Germ
open ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion
variable {p : Setup l τ k}
    {i : ℕ} {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {G : Dens (fine l M)} {E : Branch l M β τ (candidate i p.t β A G)}
    {ε σ : ℝ} {J : Field (fine l M) → ℂ} {hσ : 0 ≤ σ}
    {W : Comparison.Window l M}
    (move : Move p.s₁ p.s₂ p.R p.K p.t p.c ε p.ε B E W)
    (channel : Channel p.s₂ B E J p.c ε p.ε ξ Z μ₁ H₁ hσ)
    (z : SingleChart p.t)
    {D : AnglesAt l M}
    (stage : Stage M (fine l M) p.t p.c D)

include stage z in
lemma Stage.actual {U : Field M} (h : InPatch p U) :
    ‖through p D U‖ ≤ p.c ∧ view p (through p D) U = stage.field U := by
  obtain ⟨u,r,rfl⟩ := h
  obtain ⟨y,b,g,e⟩ := stage.read u r
  have f : through p D (expPoint p.t u) = y := by
    rw [through_eval z D u r]
    funext j
    have k := e j
    have c : Box u := unit_box (r.trans stage.room)
    change evaluate (unitPoint u c) _ = (y j : ℂ) at k
    rw [realRead,eval_eq _ _ c,k,Complex.ofReal_re]
  rw [LocalLift.view,f]
  exact ⟨b,g⟩

include stage z in
lemma Stage.zero : through p D 1 = 0 := by
  rw [← exp_zero p.t,through_eval z D 0 (by simpa using p.room.live.le)]
  funext j
  have k := Stage.at_zero p.room.live stage z p.pos j
  rw [realRead,eval_eq _ _ (by intro; simp)]
  change (ev 0 (D j)).re = 0
  rw [k,Complex.zero_re]

include move channel z in
theorem Channel.installed :
    ∃ stage : Stage M (fine l M) p.t p.c channel.D,
      stage.field = stationField E channel.P p.t := by
  obtain ⟨L,O,r,f,_⟩ := channel.cert
  exact station f p.room.live move r z p.pos

#print axioms Stage.actual
#print axioms Stage.zero
#print axioms Channel.installed
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
