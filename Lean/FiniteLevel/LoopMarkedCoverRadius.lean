import LoopMarkedCoverChart
/-!
# Terminal real radial price with the actual depth decay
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

variable {V : Fin n → Chart M t b} {T K₁ : Series (Var M r)}
    {X : Fin r → Series (Fin r)} (a : Ready s δ β) (g : 0 ≤ w₁)
    (h : Panel.path C e w₁ π₁ V T K₁ X)
variable {R : Fin i → MatrixAt n} (y : Exact C π₁ e w₁ X R)
    (u : 0 < i) (v : AngleSlot M → ℝ) (z : ‖v‖ ≤ b) (hb : b ≤ 1)
    (w : ∀ j k : Fin n, Choice C.rule j k)
    (small : 3 * rowFee s δ β₀ w₁ / 2 ≤ 1)
    (f : Panel.history C π₁ e w₁ V T K₁ X)

include h in
theorem real_radial (p : 0 < b) (u : 0 < i) (v : AngleSlot M → ℝ) (y : ‖v‖ ≤ b)
    (j : Fin n) (a c : Color) :
    ‖(Ink.observed V (expPoint t v) j - 1) a c‖ ≤ ‖v‖*reduced l w₁ (i-1) := by
  cases π₁ with
  | start => exact (lt_irrefl _ u).elim
  | next past _ _ _ _ _ =>
    obtain ⟨_,_,_,_,_,price,_,stage,_,_,_,_,_,_,_,_,_,h,_,_,_⟩ := h
    rw [h]
    exact last_radius stage price p _ y j a c

open scoped Matrix.Norms.L2Operator
include h in
lemma filler_radial (p : 0 < b) (u : 0 < i) (v : AngleSlot M → ℝ)
    (y : ‖v‖ ≤ b) (j : Fin n) :
    (filler e j (Ink.observed V (expPoint t v))).cost ≤ ‖v‖ * last d l w₁ i := by
  change ‖single _ _ _‖ ≤ _
  unfold single
  refine (norm_sum_le _ _).trans ?_
  simp only [Square.letter,norm_atom]
  have k := sum_le_sum (s:=fibre (Panel.labels e) j)
    (fun z _ => real_radial C π₁ e h p u v y j (Ink.left (Panel.labels e) z)
      (Ink.right (Panel.labels e) z))
  rw [last,mul_left_comm]
  simpa [card,copies] using k

#print axioms real_radial
#print axioms filler_radial
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

