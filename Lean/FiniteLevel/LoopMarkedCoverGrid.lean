import LoopMarkedCoverFloor
/-!
# One-step metric comparison for actual parent sites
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

def gap (x y : Site M) := dist (locate x) (locate y)

lemma separation (q : Fin n → Site (fine l M)) (j k : Fin n) :
    distance q j k = gap (q j) (q k) / (l.val:ℝ) := by
  rw [distance,scaledSite,scaledSite,Ward.Path.scaled (by positivity),gap]
  ring

lemma parent_gap (x y : Site (fine l M)) :
    |gap (parent l M x) (parent l M y) - gap x y / (l.val:ℝ)| ≤ 6 := by
  have h₁ : dist (pin l M (locate (parent l M x))) (scaledSite l x) ≤ 3 := pin_bound x
  have h₂ : dist (pin l M (locate (parent l M y))) (scaledSite l y) ≤ 3 := pin_bound y
  have d : dist (scaledSite l x) (scaledSite l y) = gap x y / (l.val:ℝ) := by
    rw [scaledSite,scaledSite,Ward.Path.scaled (by positivity),gap]
    ring
  rw [← d,gap,← (iso l M).dist_eq]
  apply abs_sub_le_iff.mpr
  constructor
  · have w := dist_triangle4 (pin l M (locate (parent l M x))) (scaledSite l x)
      (scaledSite l y) (pin l M (locate (parent l M y)))
    rw [dist_comm] at h₂
    linarith only [w,h₁,h₂]
  have w := dist_triangle4 (scaledSite l x) (pin l M (locate (parent l M x)))
    (pin l M (locate (parent l M y))) (scaledSite l y)
  rw [dist_comm] at h₁
  linarith only [w,h₁,h₂]

#print axioms separation
#print axioms parent_gap
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

