import LoopMarkedRoute
/-!
# The exact stationary path of a plan is an admissible direct interval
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

variable {H₂ β₀ : ℝ} (room : Funds p Z μ₁ H₂)
    {Y : Field M → ℂ} {U : (Field N → ℂ) → Field M → ℂ}
    (π₁ : Plan p.s₁ p.s₂ p.R p.K p.t p.c τ p.ε ξ Z μ₁ H₁ hσ N β₀ k i M β Y U)

include move channel room in
lemma Channel.way :
    Passage p (chartFee Z/l.val) (height p.t H₁ H₂) (stationField E channel.P p.t) := by
  obtain ⟨stage,v⟩ := channel.installed move room.chart
  have gate : Continuation.Gate p.t := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,g,_⟩ := move.data
    exact g
  refine ⟨rfl,gate,_,channel.travels move room.chart room.clear,channel.sensors room,?_⟩
  intro U u
  rw [(stage.actual room.chart u).2,v]

include π₁ room in
theorem Plan.route :
    Route p (chartFee Z/l.val) (height p.t H₁ H₂) π₁.back π₁.sites i := by
  induction π₁ with
  | start => exact .stop
  | next _ _ _ _ push read ih => exact ih.append (read.way push room)

#print axioms Channel.way
#print axioms Plan.route
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
