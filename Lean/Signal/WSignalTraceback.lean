import WSignalRecent
/-!
# A terminal field for each fine trial, chosen before any Wilson observable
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

def Traceback : ∀ {i M β J U}, Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U →
    Fields N → Fields M → Prop
  | _,_,_,_,_, .start _, x, y => y = x
  | _,_,_,_,_, .next (i:=i₁) (M:=M₁) (β:=β₁) (ε:=ε₁) (B:=B₁) (E:=E₁) past .., x, y =>
    ∃ (v : Fields (fine l M₁)) (Z₀ : CoreForm E₁ t 0) (u : Space2 l M₁),
      Traceback past x v ∧
      Same (q l τ i₁ (fine l M₁) β₁) (lowLift B₁ y + offsetAt Z₀ ε₁ u) v ∧
      q l τ i₁ (fine l M₁) β₁ v v = q l τ (i₁+1) M₁ (β₁/l.val) y y + ‖u‖^2

theorem exists_trace (ht : 0 < τ) (hb : 0 ≤ b) (x : Fields N) :
    ∃ y, Traceback π₁ x y := by
  induction π₁ with
  | start => exact ⟨x,rfl⟩
  | next past he sq _ mv read ih =>
    obtain ⟨v,a⟩ := ih
    obtain ⟨y,w,u,g,e⟩ := one_fit mv read ht he sq hb v
    exact ⟨y,v,w,u,a,g,e⟩

theorem inherits (ht : 0 < τ) (hb : 0 ≤ b) {x y : Fields M}
    (a : Same (q l τ i M β) x y) :
    Same (q l τ 0 N β₀) (ladder π₁ x) (ladder π₁ y) := by
  induction π₁ with
  | start => exact a
  | next past he sq _ mv read ih => exact ih (one_change mv read ht he sq hb a)

#print axioms Traceback
#print axioms exists_trace
#print axioms inherits
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
