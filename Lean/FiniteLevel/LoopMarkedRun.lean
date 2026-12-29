import LoopMarkedTrail
/-!
# Iteration on the signed retained integral under a deterministic price test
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


variable {u : Fin C.word.length → Axis}
    (hb : 0 < b) (small : b ≤ 1) (z : SingleChart t) (ht : 0 < t)
    (env : Envelope s σ B₀ w₁) (multi : Multiplicity (ColourPath.bases C) u B₀)

include hb small z ht env multi in

theorem Plan.run [NeZero C.word.length] (a : Ready s δ β)
    (rates : π₁.Prices C w₁) :
    ∃ (V : Boxes C M t b) (T K₁ : Book C M), π₁.Keeps C w₁ V T K₁ := by
  induction π₁ with
  | start adm =>
    have p := gain_pos s δ
    have g := env.size
    have y := p.trans_le a.active
    exact ⟨ColourPath.cells t b C,0,0,fun _ => rfl,⟨rfl,rfl,rfl⟩,
      open_account l adm C _ hσ (by unfold fixed; positivity) small⟩
  | @next j M β ε A G B E J U W past he sq h move read ih =>
    obtain ⟨V,T,K₁,f,v,acc⟩ := ih a.prev rates.1
    obtain ⟨u₁,u₂⟩ := a.pay sq
    have pay := past.normal (w₁:=w₁) ((gain_pos _ _).trans_le a.prev.active) sq
    obtain ⟨W₁⟩ := move.returns.forms 0 (by simpa using hb.le)
    rw [← pay] at acc
    obtain ⟨stage,st,L,Y,fits,cost,new,_⟩ :=
      transit hb W₁ move z ht h (env.over j) (past.count C multi)
        u₁ u₂ (rates.2 V f) read.quarter read.cert acc
    rw [pay] at new
    refine ⟨_,_,_,?_,⟨V,T,K₁,v,stage,W₁,L,Y,st,fits,cost,rfl,rfl,rfl⟩,new⟩
    intro j
    change (V j).value ∘ stage.field = _
    rw [st,f j]
    rfl

#print axioms Plan.run
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
