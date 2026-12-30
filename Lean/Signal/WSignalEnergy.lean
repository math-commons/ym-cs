import WSignalTraceback
/-!
# Telescoping the field energy along a Wilson traceback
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

include π₁ in
theorem q_positive (ht : 0 < τ) (u : 0 < β₀) : Schur.Positive (code l τ i M) := by
  have g : Schur.History M β (code l τ i M) := by
    induction π₁ with
    | start => exact .start _ u
    | next _ _ _ _ _ _ ih => exact .advance ih ht
  exact (Schur.history g).2.1

include π₁ in
lemma q_nn (ht : 0 < τ) (u : 0 < β₀) (x : Fields M) :
    0 ≤ q l τ i M β x x := metric_nn (q_positive π₁ ht u) x

lemma savings {x : Fields N} {y : Fields M} (h : Traceback π₁ x y) :
    0 ≤ q l τ 0 N β₀ x x - q l τ i M β y y := by
  induction π₁ with
  | start =>
    change y = x at h
    rw [h,sub_self]
  | next past he sq u mv rd ih =>
    obtain ⟨v,Z,u,t,_,e⟩ := h
    have a := ih t
    linarith only [e,a,sq_nonneg ‖u‖]

#print axioms q_positive
#print axioms q_nn
#print axioms savings
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
