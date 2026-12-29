import LoopMarkedObserve
/-!
# Composed stationary reads, projected sites and deterministic prices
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
    (C : Contour N)
    (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U)

def reduced (l : ℕ+) (w₁ : ℝ) (i : ℕ) := w₁ / (l.val:ℝ)^i

def enlarged (l : ℕ+) (B₀ : ℝ) (i : ℕ) := (l.val:ℝ)^i * B₀

namespace Plan

def back : ∀ {i M β J U}, Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U →
    Field M → Field N
  | _,_,_,_,_, .start _ => id
  | _,_,_,_,_, .next (E := E) old _ _ _ _ read => old.back ∘ stationField E read.P t

def sites : ∀ {i M β J U}, Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U →
    Site N → Site M
  | _,_,_,_,_, .start _ => id
  | _,_,_,_,_, .next (M := M) old .. => parent l M ∘ old.sites

def locations := π₁.sites ∘ ColourPath.bases C

def PriceAt (w₁ : ℝ) : Prop :=
  ∀ V : Fin C.word.length → Chart M t b,
    (∀ j, (V j).value = (ColourPath.cells t b C j).value ∘ π₁.back) →
    MatrixPrice l hσ (π₁.locations C) V (reduced l w₁ i)

def Prices (w₁ : ℝ) :
    ∀ {i M β J U}, Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U → Prop
  | _,_,_,_,_, .start _ => True
  | _,_,_,_,_, .next old .. => old.Prices w₁ ∧ old.PriceAt C w₁

theorem scales (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U) :
    β * (l.val:ℝ)^i = β₀ := by
  induction π₁ with
  | start => simp
  | next _ _ _ _ _ _ ih => rw [pow_succ]; exact Eq.trans (by field_simp) ih

#print axioms Plan.back
#print axioms Plan.sites
#print axioms Plan.Prices
#print axioms Plan.scales
end Plan
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
