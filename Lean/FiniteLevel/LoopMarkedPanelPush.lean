import LoopMarkedPanelTrace
/-!
# Jointly transporting the full repeated matrix alphabet through the physical plan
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
variable {r : ℕ} {d : ℕ+} (e : Fin r ≃ Fin (4*n) × Fin d.val)

variable {u : Fin n → Axis}
    (hb : 0 < b) (small : b ≤ 1) (z : SingleChart t) (ht : 0 < t)
    (env : Envelope s σ (tagCost d B₀) w₁) (multi : Multiplicity (C.origin) u B₀)

variable (ok : C.valid)
include ok hb small z ht env multi in
theorem push [NeZero r] (a : Ready s δ β) (rates : prices C w₁ π₁) :
    ∃ (V : Fin n → Chart M t b) (T K₁ : Series (Var M r)) (X : Fin r → Series (Fin r)),
      history C π₁ e w₁ V T K₁ X := by
  induction π₁ with
  | start adm =>
    have p := gain_pos s δ
    have g := env.size
    have y := p.trans_le a.active
    refine ⟨C.linear t b,0,0,0,fun _ => rfl,⟨rfl,rfl,rfl,rfl⟩,
      first e small C ok adm (by unfold fixed; positivity),?_,fun k => (lt_irrefl _ k).elim⟩
    intro j
    rw [incident_zero,Pi.zero_apply,sub_zero,norm_zero,totalBill]
    exact div_nonneg (mul_nonneg zero_le_two (unit_nn y g a.cut)) y.le
  | @next j M β ε A G B E J U W past he sq h move read ih =>
    obtain ⟨V,T,K₁,X,f,v,acc,bills,_⟩ := ih a.prev rates.1
    obtain ⟨u₁,u₂⟩ := a.pay sq
    have pb := (gain_pos _ _).trans_le a.prev.active
    have pay := past.normal (w₁:=w₁) pb sq
    obtain ⟨W₁⟩ := move.returns.forms 0 (by simpa using hb.le)
    have cv := copies_all e u _ (count C past multi)
    rw [show tagCost d (enlarged l B₀ j) = enlarged l (tagCost d B₀) j by unfold tagCost enlarged; ring] at cv
    have prev := acc
    rw [← pay] at acc
    obtain ⟨stage,st,L,Y,fits,zero,signed,cost,sharp,new,safe⟩ :=
      Ledger.transit hb W₁ move z ht h (env.over j) cv u₁ u₂ read.quarter read.cert
        e C.rule V (price_all e V _ (rates.2 V f)) acc
    rw [pay] at new
    obtain ⟨L₀,k,_,transfer,m⟩ := oneModel (q:=sites C past ∘ slot (labels e)) (hσ:=hσ) W₁ e V he a.cut fits
    refine ⟨_,_,_,_,?_,⟨V,T,K₁,X,v,rates.2 V f,prev,stage,W₁,L₀,Y,st,k,zero,signed,cost,transfer _ _ sharp,
      rfl,rfl,rfl,rfl⟩,new,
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
end Panel
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

