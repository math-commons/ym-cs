import WSignalStage
/-!
# Choosing compatible one-step representatives and an exact energy difference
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

variable {A₀ : Field (fine l M) → ℝ} {B₁ : Branch l M β τ A₀}
    {E₁ : Branch l M β τ (candidate i t β A₀ G)}
    {J₁ : Field (fine l M) → ℂ} {U₁ : (Field N → ℂ) → Field (fine l M) → ℂ}
    {W : Comparison.Window l M}
    (mv : Move s₀ s R K t b ε δ B₁ E₁ W)
    (read : Channel s B₁ E₁ J₁ b ε δ ξ Z μ₁ H₁ hσ)
    (ht : 0 < τ) (he : 0 < ε) (sq : β*ε^2 = (l.val:ℝ))

include ht mv read he sq in
lemma one_match (Z₀ : CoreForm E₁ t 0) :
    YMCS.Curvature.Block.Matched (q l τ i (fine l M) β) (q l τ (i+1) M (β/l.val))
      (fun y z => lowLift B₁ y + offsetAt Z₀ ε z) := by
  have a := link_match mv (Inputs.solved read.built) ht he sq Z₀
  rwa [stage read.built] at a

include ht mv read he sq in
lemma one_fit (hb : 0 ≤ b) (x : Fields (fine l M)) :
    ∃ (y : Fields M) (Z₀ : CoreForm E₁ t 0) (u : Space2 l M),
      Same (q l τ i (fine l M) β) (lowLift B₁ y + offsetAt Z₀ ε u) x ∧
      q l τ i (fine l M) β x x = q l τ (i+1) M (β/l.val) y y + ‖u‖^2 := by
  obtain ⟨Z₀⟩ := mv.returns.forms 0 (by simpa)
  have a := one_match mv read ht he sq Z₀
  obtain ⟨y,u,v,t⟩ := a.fit x
  refine ⟨y,Z₀,u,v,?_⟩
  rw [← v x,a.symm,← v,t,real_inner_self_eq_norm_sq]

include ht mv read he sq in
lemma one_change (hb : 0 ≤ b) {x y : Fields M}
    (a : Same (q l τ (i+1) M (β/l.val)) x y) :
    Same (q l τ i (fine l M) β) (lowMap B₁ x) (lowMap B₁ y) := by
  obtain ⟨Z₀⟩ := mv.returns.forms 0 (by simpa)
  have z : offsetAt Z₀ ε 0 = 0 := by
    funext c x j
    simp [offsetAt,Slice.offset,filled,fill]
  simpa only [z,add_zero] using! (one_match mv read ht he sq Z₀).change a 0

#print axioms one_match
#print axioms one_fit
#print axioms one_change
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
