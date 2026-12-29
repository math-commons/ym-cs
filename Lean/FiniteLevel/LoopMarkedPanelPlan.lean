import LoopMarkedPanelModel
/-!
# Matrix price requirements and counting every anchor across parentings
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


namespace Panel
open Ink (slot)


def sites := π₁.sites ∘ C.origin

def matrixBill (w₁ : ℝ) : Prop :=
  ∀ V : Fin n → Chart M t b,
    (∀ j, (V j).value = (C.linear t b j).value ∘ π₁.back) →
    MatrixPrice l hσ (sites C π₁) V (reduced l w₁ i)

def prices (w₁ : ℝ) :
    ∀ {i M β J U}, Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U → Prop
  | _,_,_,_,_, .start _ => True
  | _,_,_,_,_, .next old .. => prices w₁ old ∧ matrixBill C old w₁

include π₁ in
theorem count {u : Fin n → Axis} (h : Multiplicity C.origin u B₀) :
    Multiplicity (sites C π₁) u (enlarged l B₀ i) := by
  induction π₁ with
  | start => simpa [enlarged,sites,Plan.sites] using h
  | next _ _ _ _ _ _ ih =>
    rw [enlarged,pow_succ',mul_assoc]
    exact ih.round

#print axioms sites
#print axioms prices
#print axioms count
end Panel
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

