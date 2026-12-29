import LoopMarkedCoverBoxCount
/-!
# Real separation of translated squares at distinct transverse levels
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
    (sj : z ≠ j) (sq : z ≠ q) (t₀ : 0 < σ) {α : ℝ}
    (p₁ : 0 < α) (sep : α ≤ σ * ((y z-x z).valMinAbs.natAbs:ℝ) / (l.val:ℝ)^i)

include sj sq t₀ p₁ sep in
theorem square_across :
    Across (Panel.single (squareLoop x j q a)) (Panel.single (squareLoop y j q a)) l i σ α := by
  refine ⟨p₁,?_⟩
  intro r s
  refine sep.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ t₀.le) (by positivity))
  change _ ≤ gap (ColourPath.bases (squareLoop x j q a) r)
    (ColourPath.bases (squareLoop y j q a) s)
  rw [square_edge,square_edge]
  have b := gap_axis (planar x j q (turnX a r.val) (turnY a r.val))
    (planar y j q (turnX a s.val) (turnY a s.val)) z
  rwa [off_plane _ _ _ _ _ _ sj sq,off_plane _ _ _ _ _ _ sj sq] at b

#print axioms square_across
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

