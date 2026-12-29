import LoopMarkedCoverCircleSite
import LoopGeometry
/-!
# Direct identification with the links of the winding Wilson contour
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

variable (x : Site N) (j : Axis)

lemma wind_length : (wind x j).word.length = (N j).val := by
  simp [wind,forward]

lemma wind_bound (u : Fin (wind x j).word.length) : u.val < (N j).val :=
  lt_of_lt_of_eq u.isLt (wind_length x j)

lemma wind_link (u : Fin (wind x j).word.length) :
    ColourPath.bases (wind x j) u = tick x j u.val := by
  have d : ColourPath.direction (wind x j) u = (j,false) := by
    simp [ColourPath.direction,wind,forward]
  rw [ColourPath.bases,edge,d]
  change (links (1 : Field N)).endAt x ((List.replicate (N j).val (j,false)).take u.val) = _
  rw [List.take_replicate,Links.endAt]
  simp [links,List.sum_replicate,tick,wind_bound x j u |>.le]

lemma wind_distance (m n : Fin (wind x j).word.length) :
    gap (ColourPath.bases (wind x j) m) (ColourPath.bases (wind x j) n) =
      (span (wind x j).word.length m.val n.val : ℝ) := by
  rw [wind_link,wind_link,tick_diff _ _ (wind_bound _ _ m) (wind_bound _ _ n)]
  exact congrArg (fun u => (span u m.val n.val : ℝ)) (wind_length x j).symm

#print axioms wind_length
#print axioms wind_link
#print axioms wind_distance
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

