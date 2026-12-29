import LoopMarkedCoverBoxEdge
/-!
# The shorter cyclic clearing arc works on all translated physical squares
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

lemma travel_control (a i j k : ℕ) (hi : i < 4*a) (hj : j < 4*a) (hk : k < 4*a)
    (h : span (4*a) k i ≤ span (4*a) i j) :
    travel a k i ≤ 4 + 2 * travel a i j := by
  have t := (chord a k i hk hi).1
  have u := (chord a i j hi hj).2
  omega

include diff hj hq in
lemma square_reach (σ : ℝ) (u : 0 ≤ σ) :
    Reach (Panel.single (squareLoop x j q a)) circle σ (σ/2) (2*σ) := by
  refine ⟨by positivity,?_⟩
  intro r s t h
  change t ∈ nearHull r s at h
  have e := (mem_filter.mp h).2
  have g := side_length x j q a
  have b := congrArg (fun n => span n t.val r.val) g
  have c := congrArg (fun n => span n r.val s.val) g
  have w := travel_control a _ _ _ (edge_index x j q a r) (edge_index x j q a s)
    (edge_index x j q a t) (b.symm.le.trans (e.trans c.le))
  change σ/2*gap (ColourPath.bases (squareLoop x j q a) t) (ColourPath.bases (squareLoop x j q a) r) ≤
    2*σ + σ*gap (ColourPath.bases (squareLoop x j q a) r) (ColourPath.bases (squareLoop x j q a) s)
  rw [square_gap x j q a diff hj hq,square_gap x j q a diff hj hq]
  have y : (travel a t.val r.val:ℝ) ≤ 4+2*(travel a r.val s.val:ℝ) := by exact_mod_cast w
  linarith only [mul_le_mul_of_nonneg_left y u]

#print axioms travel_control
#print axioms square_reach
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

