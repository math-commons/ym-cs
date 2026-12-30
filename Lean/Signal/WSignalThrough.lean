import WSignalStation
/-!
# The recorded gauge-fixed history and the pure Schur lift agree in the fine quotient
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
open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace

open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
variable {l : ℕ+} {M N : Shape} {β₀ β τ t b ε δ ξ Z μ₁ H₁ : ℝ}
    {m H R K : ℝ} {s₀ s : Scale l m H}
    {σ : ℝ} {hσ : 0 ≤ σ} {k : ℤ}
    {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {i : ℕ} {G : Dens (fine l M)} {E : Branch l M β τ (candidate i t β A G)}
    {J : Field M → ℂ} {U : (Field N → ℂ) → Field M → ℂ}
    {w₁ B₀ : ℝ}
    {n : ℕ} (C : Panel.Family N n)
    (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U)


namespace Signal
open YMCS.Curvature.Block
open scoped RealInnerProductSpace

theorem transfer_back (ht : 0 < τ) (hb : 0 ≤ b) {V : ℝ → Field M} {x : Fields M}
    (h : atIdentity V (vel (asSpace x))) :
    ∃ y : Fields N, atIdentity (π₁.back ∘ V) (vel (asSpace y)) ∧
      Same (q l τ 0 N β₀) y (ladder π₁ x) := by
  induction π₁ with
  | start => exact ⟨x,h,Same.refl _ _⟩
  | next past he sq _ mv read ih =>
    obtain ⟨y,c,a⟩ := transfer_station mv read ht h
    obtain ⟨v,p,e⟩ := ih c
    exact ⟨v,p,e.trans (inherits past ht hb a)⟩

#print axioms transfer_back
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
