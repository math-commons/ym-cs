import LoopMarkedCoverBoxWest
/-!
# Actual square slots have the computed metric and projected axes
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

variable (x y : Site N) (j q z : Axis) (a : ℕ)
    (diff : j ≠ q) (p : 0 < a) (hj : 2*a ≤ (N j).val) (hq : 2*a ≤ (N q).val)
variable (r s : Fin (squareLoop x j q a).word.length)

lemma edge_index : r.val < 4*a :=
  lt_of_lt_of_eq r.isLt (side_length x j q a)

lemma square_edge :
    ColourPath.bases (squareLoop x j q a) r =
      planar x j q (turnX a r.val) (turnY a r.val) := by
  rw [at_side]
  change baseAt x _ _ _ = _
  unfold turnX turnY
  split_ifs
  · exact bottom _ _ _ _ _ _ (by omega)
  · exact right _ _ _ _ _ _ (by omega) (by omega)
  · exact top _ _ _ _ _ _ (by omega) (by omega)
  exact left _ _ _ _ _ _ (by omega) (edge_index _ _ _ _ _)

include diff hj hq in
lemma square_gap :
    gap (ColourPath.bases (squareLoop x j q a) r) (ColourPath.bases (squareLoop x j q a) s) =
      (travel a r.val s.val : ℝ) := by
  rw [square_edge,square_edge]
  exact planar_gap x j q a diff hj hq (turn_small _ _).1 (turn_small _ _).2
    (turn_small _ _).1 (turn_small _ _).2

#print axioms edge_index
#print axioms square_edge
#print axioms square_gap
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

