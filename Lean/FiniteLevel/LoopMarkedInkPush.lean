import LoopMarkedInkLogs
/-!
# Simultaneous inherited four-entry Wilson estimate through all cuts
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

namespace Ink
variable {r : ℕ} (e : Fin r ≃ Fin C.word.length × Color × Color)

variable {u : Fin C.word.length → Axis}
    (hb : 0 < b) (small : b ≤ 1) (z : SingleChart t) (ht : 0 < t)
    (env : Envelope s σ (4*B₀) w₁) (multi : Multiplicity (ColourPath.bases C) u B₀)

include hb small z ht env multi in
theorem push [NeZero r] (a : Ready s δ β) (rates : π₁.Prices C w₁) :
    ∃ (V : Boxes C M t b) (T K₁ : Series (Var M r)) (X : Fin r → Series (Fin r)),
      Tracks C π₁ e w₁ V T K₁ X := by
  induction π₁ with
  | start adm =>
    have p := gain_pos s δ
    have g := env.size
    have y := p.trans_le a.active
    refine ⟨ColourPath.cells t b C,0,0,0,fun _ => rfl,⟨rfl,rfl,rfl,rfl⟩,
      start small e adm (by unfold fixed; positivity),?_,fun k => (lt_irrefl _ k).elim⟩
    intro j
    rw [incident_zero,Pi.zero_apply,sub_zero,norm_zero,totalBill]
    exact div_nonneg (mul_nonneg zero_le_two (unit_nn y g a.cut)) y.le
  | @next j M β ε A G B E J U W past he sq h move read ih =>
    obtain ⟨V,T,K₁,X,f,v,acc,bills,_⟩ := ih a.prev rates.1
    obtain ⟨u₁,u₂⟩ := a.pay sq
    have pb := (gain_pos _ _).trans_le a.prev.active
    have pay := past.normal (w₁:=w₁) pb sq
    obtain ⟨W₁⟩ := move.returns.forms 0 (by simpa using hb.le)
    have cv := copies e u _ (past.count C multi)
    rw [show 4 * enlarged l B₀ j = enlarged l (4*B₀) j by unfold enlarged; ring] at cv
    rw [← pay] at acc
    obtain ⟨stage,st,L,Y,fits,cost,sharp,new,safe⟩ :=
      State.transit hb W₁ move z ht h (env.over j) cv u₁ u₂ read.quarter read.cert
        e V (copy_price e V _ (rates.2 V f)) acc
    rw [pay] at new
    obtain ⟨L₀,k,_,m⟩ := oneModel W₁ e V he a.cut fits
    refine ⟨_,_,_,_,?_,⟨V,T,K₁,X,v,stage,W₁,L₀,Y,st,k,cost,rfl,rfl,rfl,rfl⟩,new,
      ?_,fun _ => safe⟩
    · intro j
      change (V j).value ∘ stage.field = _
      rw [st,f j]
      rfl
    intro i
    rw [roll hb stage z ht,← m i,add_sub_add_comm]
    exact ((norm_add_le _ _).trans (add_le_add (bills i) (sharp.small i))).trans
      (past.paid pb env.size a.cut env.lrg sq)

#print axioms push
end Ink
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
