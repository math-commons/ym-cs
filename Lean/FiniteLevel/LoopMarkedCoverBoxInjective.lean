import LoopMarkedCoverBoxFine
/-!
# Positive-link base coordinates determine the slot within each half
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

lemma same_val {k : ℕ} [NeZero k] {u v : ℕ} (w : ZMod k)
    (hu : u < k) (hv : v < k) (h : (w+u).val = (w+v).val) : u = v := by
  have y := ZMod.val_injective _ h
  rw [add_right_inj] at y
  exact (ZMod.val_natCast_of_lt hu).symm.trans ((congrArg ZMod.val y).trans (ZMod.val_natCast_of_lt hv))

include diff hj hq in
lemma recover_edge (d : directionAt j q a r.val = directionAt j q a s.val)
    (c : halfCode a r.val = halfCode a s.val)
    (h : (ColourPath.bases (squareLoop x j q a) r (directionAt j q a r.val)).val =
      (ColourPath.bases (squareLoop x j q a) s (directionAt j q a r.val)).val) : r = s := by
  rw [square_edge,square_edge] at h
  have y := turn_small a r.val
  have u := turn_small a s.val
  apply Fin.ext
  unfold directionAt at d h
  by_cases e : horizontal a r.val <;> by_cases f : horizontal a s.val <;> simp [e,f] at d
  · rw [if_pos e,at_first _ _ _ diff,at_first _ _ _ diff] at h
    have v := (N j).pos
    exact horizontal_inj c e f (same_val _ (by omega) (by omega) h)
  · exact (diff d).elim
  · exact (diff d.symm).elim
  rw [if_neg e,at_second _ _ _ diff,at_second _ _ _ diff] at h
  have v := (N q).pos
  exact vertical_inj (edge_index _ _ _ _ r) (edge_index _ _ _ _ s) c e f
    (same_val _ (by omega) (by omega) h)

#print axioms same_val
#print axioms recover_edge
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

