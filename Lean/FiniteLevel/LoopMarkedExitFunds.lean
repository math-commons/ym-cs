import LoopMarkedExitMatch
/-!
# All actual intermediate signed panels from a single setup budget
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
variable {l : ℕ+} {M N : Shape} {β₀ β τ t b ε δ ξ Z μ₁ H₁ : ℝ}
    {m H R K : ℝ} {s₀ s : Scale l m H}
    {σ : ℝ} {hσ : 0 ≤ σ} {k : ℤ}
    {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {i : ℕ} {G : Dens (fine l M)} {E : Branch l M β τ (candidate i t β A G)}
    {J : Field M → ℂ} {U : (Field N → ℂ) → Field M → ℂ}
    {w₁ B₀ : ℝ}
    {n : ℕ} (C : Panel.Family N n)
    (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U)


namespace PairSum
open Panel
open Ink (slot)
variable {r : ℕ} {d : ℕ+} (e : Fin r ≃ Fin (4*n) × Fin d.val)

open Combined.Axial
open YMCS.Marked.XJ.Match.Compatible
variable {p : Setup l τ k}
    {H₂ : ℝ} (room : Funds p Z μ₁ H₂)
    (path₀ : Plan p.s₁ p.s₂ p.R p.K p.t p.c τ p.ε ξ Z μ₁ H₁ hσ N β₀ k i M β J U)
    (same : σ = rateOut p.s₂) [NeZero n] (ok : C.valid)
    {u : Fin n → Axis}
    (env : Envelope p.s₂ σ (tagCost d B₀) (budget p H₁ H₂))
    (multi : Multiplicity C.origin u B₀) (a : Ready p.s₂ p.ε β)

include room same ok env multi a in
theorem supply :
    Supplied C (repeatCode d n) (budget p H₁ H₂) path₀ := by
  induction path₀ with
  | start => exact True.intro
  | next old he sq h move read ih =>
    refine ⟨ih a.prev,?_⟩
    exact Panel.all room _ same C ok d env multi (Nat.succ_pos _) a

#print axioms supply
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

