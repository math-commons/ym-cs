import LoopMarkedPairSumExtract
/-!
# The terminal real filler entry bound from the last recorded incoming matrix price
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

lemma disk_norm {A : Type} (F : Series A) (x : A → ℂ) (h : disk x) :
    ‖ev x F‖ ≤ ‖F‖ := by
  exact (tsum_of_norm_bounded (absolute F).1.hasSum (fun k =>
    Evaluation.bounded (character x h) k F)).trans (absolute F).2

lemma last_step {V : Fin n → Chart (fine l M) t b}
    {D : AngleSlot (fine l M) → Series (AngleSlot M)} (stage : Stage M (fine l M) t b D)
    {q : Fin n → Site (fine l M)} (k : MatrixPrice l hσ q V w₁)
    (v : AngleSlot M → ℝ) (y : ‖v‖ ≤ b) (j : Fin n) (a c : Color) :
    ‖(Ink.observed (stage.pull ∘ V) (expPoint t v) j - 1) a c‖ ≤ w₁ := by
  obtain ⟨u,p,g,_⟩ := stage.read v y
  change ‖(V j).entryValue a c (stage.field (expPoint t v))‖ ≤ _
  have d := unit_box (p.trans stage.room)
  rw [← g,← (V j).entry_read a c u p d]
  exact (disk_norm _ _ (rc_unit d)).trans ((boundNorm _ _).trans (k j a c))

variable {V : Fin n → Chart M t b} {T K₁ : Series (Var M r)}
    {X : Fin r → Series (Fin r)} (a : Ready s δ β) (g : 0 ≤ w₁)
    (h : Panel.path C e w₁ π₁ V T K₁ X)

include h in
theorem real_price (u : 0 < i) (v : AngleSlot M → ℝ) (y : ‖v‖ ≤ b)
    (j : Fin n) (a c : Color) :
    ‖(Ink.observed V (expPoint t v) j - 1) a c‖ ≤ reduced l w₁ (i-1) := by
  cases π₁ with
  | start => exact (lt_irrefl _ u).elim
  | next past _ _ _ _ _ =>
    obtain ⟨_,_,_,_,_,price,_,stage,_,_,_,_,_,_,_,_,_,h,_,_,_⟩ := h
    rw [h]
    exact last_step stage price _ y j a c

#print axioms disk_norm
#print axioms last_step
#print axioms real_price
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

