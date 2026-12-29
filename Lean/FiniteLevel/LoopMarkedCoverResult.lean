import LoopMarkedCoverRatio
/-!
# A single exact Gram list works on the whole terminal patch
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


namespace PairSum
open Panel
open Ink (slot)
variable {r : ℕ} {d : ℕ+} (e : Fin r ≃ Fin (4*n) × Fin d.val)

variable {μ κ a₀ η : ℝ} {ub : Fin n → Axis}
    (a : Ready s δ β) (g : 0 ≤ w₁)
    (po : 0 < b) (hb : b ≤ 1)
    (w : ∀ j k : Fin n, Choice C.rule j k)
    (mu : 0 < μ) (lrg : 2 ≤ l.val)
    (multi : Multiplicity C.origin ub B₀) (b₀ : 0 ≤ B₀)
    (geo : Geometry C w μ κ π₁ a₀) (rp : Room s δ w₁ β d μ κ B₀ i)
    (out : Panel.Output C π₁ e w₁)

def Control (w : ∀ j k : Fin n, Choice C.rule j k) (w₁ a₀ : ℝ) : Prop :=
  ∃ (V : Fin n → Chart M t b) (T K₁ : Series (Var M r)) (X : Fin r → Series (Fin r))
    (R : Fin i → MatrixAt n), Panel.history C π₁ e w₁ V T K₁ X ∧ Exact C π₁ e w₁ X R ∧
    ∀ (v : AngleSlot M → ℝ), ‖v‖ ≤ b →
      J (expPoint t v) ≠ 0 ∧
      ‖(Real.exp (PairSum.rate C.rule R w) : ℂ) *
      (U (C.mark (Laws.start N β₀ k).a) (expPoint t v) / J (expPoint t v)) - C.rule.fn 1‖ ≤
      Real.exp (ceiling n i d s δ w₁ β₀ a₀ ‖v‖) - 1

include a g po hb mu lrg multi b₀ geo rp out in
theorem control : Control C π₁ e w w₁ a₀ := by
  obtain ⟨V,T,K₁,X,f,z⟩ := out
  obtain ⟨R,y⟩ := extract C π₁ e a g f.2.1
  refine ⟨V,T,K₁,X,R,f,y,?_⟩
  intro v h
  exact ⟨(z.2.2 v h).1,patch_ratio C π₁ e a g y v h hb w f mu lrg multi b₀ geo po
    le_rfl rp (h.trans hb)⟩

#print axioms Control
#print axioms control
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

