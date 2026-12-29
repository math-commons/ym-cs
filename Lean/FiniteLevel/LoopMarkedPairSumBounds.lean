import LoopMarkedPairSumTerminal
/-!
# Scalar and filler costs uniform over all contour occurrences and chronological levels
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

open scoped Matrix.Norms.L2Operator
include h in
lemma filler_price (u : 0 < i) (v : AngleSlot M → ℝ) (y : ‖v‖ ≤ b) (j : Fin n) :
    (filler e j (Ink.observed V (expPoint t v))).cost ≤ copies d * reduced l w₁ (i-1) := by
  change ‖single _ _ _‖ ≤ _
  unfold single
  refine (norm_sum_le _ _).trans ?_
  simp only [Square.letter,norm_atom]
  have k := sum_le_sum (s:=fibre (Panel.labels e) j)
    (fun z _ => real_price C π₁ e h u v y j (Ink.left (Panel.labels e) z) (Ink.right (Panel.labels e) z))
  simpa [card,copies] using k

variable {R : Fin i → MatrixAt n} (y : Exact C π₁ e w₁ X R)

include y in
lemma Exact.entry (u : Fin i) (j k : Fin n) : |R u j k| ≤ rowFee s δ β₀ w₁ :=
  (single_le_sum (f:=fun k => |R u j k|) (fun _ _ => abs_nonneg _)
    (mem_univ k)).trans ((y.rows C π₁ e u).2 j)

include y in
lemma Exact.small (z : 3 * rowFee s δ β₀ w₁ / 2 ≤ 1)
    (u : Fin i) (j k : Fin n) : 3*|R u j k|/2 ≤ 1 :=
  le_trans (by gcongr;exact y.entry C π₁ e u j k) z

#print axioms filler_price
#print axioms Exact.entry
#print axioms Exact.small
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

