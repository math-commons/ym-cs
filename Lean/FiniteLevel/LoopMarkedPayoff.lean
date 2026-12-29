import LoopMarkedPredict
/-!
# Exact physical contraction and central error at arbitrary depth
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


namespace Plan

def Outcome (w₁ : ℝ) : Prop :=
  (∀ v : AngleSlot M → ℝ, ‖v‖ ≤ b → J (expPoint t v) ≠ 0) ∧
  ∃ (V : Boxes C M t b) (T K₁ : Book C M) (X : Predictions C),
    π₁.Keeps C w₁ V T K₁ ∧ π₁.Leads C V X ∧
    ∀ j a, ‖incident (K₁ j) a - X j a‖ ≤ totalBill s δ β₀ w₁ β

include hb small z ht env multi in
theorem payoff [NeZero C.word.length] (hi : 0 < i) (a : Ready s δ β)
    (rates : π₁.Prices C w₁) : π₁.Outcome C w₁ := by
  constructor
  · cases π₁ with
    | start => exact (lt_irrefl _ hi).elim
    | @next j M β ε A G B E J U W past he sq h move read =>
      obtain ⟨V,T,K₁,f,_,acc⟩ := past.run C hb small z ht env multi a.prev rates.1
      obtain ⟨u₁,u₂⟩ := a.pay sq
      have pay := past.normal (w₁:=w₁) ((gain_pos _ _).trans_le a.prev.active) sq
      obtain ⟨W₁⟩ := move.returns.forms 0 (by simpa using hb.le)
      rw [← pay] at acc
      obtain ⟨_,_,_,_,_,_,_,safe⟩ :=
        transit hb W₁ move z ht h (env.over j) (past.count C multi)
          u₁ u₂ (rates.2 V f) read.quarter read.cert acc
      exact safe
  obtain ⟨V,T,K₁,acc⟩ := π₁.run C hb small z ht env multi a rates
  obtain ⟨X,x,g⟩ := π₁.predict C hb z ht env.lrg env.size a.cut
    ((gain_pos _ _).trans_le a.active) acc.2.1
  exact ⟨V,T,K₁,X,acc,x,g⟩

#print axioms Outcome
#print axioms payoff
end Plan
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
