import LoopMarkedPanelRoute
/-!
# The physical history and exact ratio with arbitrary support reserve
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

namespace Panel

include room π₁ in
theorem early (same : σ = rateOut p.s₂) {a : ℕ} (C : Family N a) :
    prices C (budget p H₁ H₂) π₁ := by
  have rt : 2*σ*(1/(l.val:ℝ)) = p.s₂.r := by
    rw [same,rateOut]
    field_simp
  induction π₁ with
  | start => exact True.intro
  | next old _ _ _ push read ih =>
    exact ⟨ih,priced hσ (old.route room) room.chart room.narrow
      (read.way push room).gate (room.afford H₁) room.slow rt C⟩



include π₁ room in
theorem all (same : σ = rateOut p.s₂) {n : ℕ} (C : Family N n) [NeZero n] (ok : C.valid) (d : ℕ+)
    {u : Fin n → Axis} {A : ℝ}
    (env : Envelope p.s₂ σ (tagCost d A) (budget p H₁ H₂))
    (multi : Multiplicity C.origin u A)
    (hi : 0 < i) (a : Ready p.s₂ p.ε β) :
    Output C π₁ (repeatCode d n) (budget p H₁ H₂) := by
  obtain ⟨V,T,K₁,X,h⟩ := push C π₁ (repeatCode d n) p.room.live (chart_small p).le
    room.chart p.pos env multi ok a (early room π₁ same C)
  exact ⟨V,T,K₁,X,h,h.formula C π₁ _ _ hi (chart_small p).le⟩

#print axioms early
#print axioms all

end Panel
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

