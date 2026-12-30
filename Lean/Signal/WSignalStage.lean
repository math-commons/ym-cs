import WSignalLink
import SchurRecursion
/-!
# Canonical Schur metrics and low transport for a recorded Wilson plan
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

def code (l : ℕ+) (τ : ℝ) : ℕ → (M : Shape) → Schur.Cov M
  | 0, M => Schur.wilson M
  | i+1, M => Schur.step l M τ (code l τ i (fine l M))

theorem stage {C : Schur.Cov M} {A : Field M → ℝ}
    (v : Inputs.Stage l τ i M β C A) : C = code l τ i M := by
  induction v with
  | start => rfl
  | step _ _ _ ih => rw [code,ih]

def q (l : ℕ+) (τ : ℝ) (i : ℕ) (M : Shape) (β : ℝ) :=
  metric β (code l τ i M)

def lowMap {A : Field (fine l M) → ℝ} (B : Branch l M β τ A) :
    Fields M →ₗ[ℝ] Fields (fine l M) :=
  { lowLift B with map_smul' := low_scalar B }

def ladder : ∀ {i M β J U}, Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U →
    Fields M →ₗ[ℝ] Fields N
  | _,_,_,_,_, .start _ => LinearMap.id
  | _,_,_,_,_, .next (B:=B) past _ _ _ _ _ => (ladder past).comp (lowMap B)

#print axioms code
#print axioms stage
#print axioms ladder
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
