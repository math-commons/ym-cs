import LoopMarkedCoverCircleWind
/-!
# Winding loops satisfy the input tests with unit multiplicity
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

lemma wind_multi :
    Multiplicity (Panel.single (wind x j)).origin (fun _ => j) 1 := by
  intro t u
  norm_cast
  apply Finset.card_le_one.mpr
  intro a y b z
  simp only [hitsAxis,mem_filter,mem_univ,true_and] at y z
  obtain ⟨rfl,h⟩ := y
  have k : (ColourPath.bases (wind x j) a j).val =
      (ColourPath.bases (wind x j) b j).val := h.trans z.2.symm
  rw [wind_link,wind_link] at k
  exact Fin.ext (tick_inj _ _ (wind_bound _ _ a) (wind_bound _ _ b) k)

lemma wind_reach (σ : ℝ) (q : 0 ≤ σ) :
    Reach (Panel.single (wind x j)) circle σ σ 0 := by
  refine ⟨le_rfl,?_⟩
  intro a b z h
  change z ∈ nearHull a b at h
  rw [zero_add]
  change σ*gap (ColourPath.bases (wind x j) z) (ColourPath.bases (wind x j) a) ≤
    σ*gap (ColourPath.bases (wind x j) a) (ColourPath.bases (wind x j) b)
  rw [wind_distance,wind_distance]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_filter.mp h).2) q

lemma loop_far (C : Contour N) (l : ℕ+) (i : ℕ) (σ : ℝ) {α : ℝ} (y : 0 < α) :
    Distant (Panel.single C) circle l i σ α :=
  ⟨y,fun _ _ h => (h trivial).elim⟩

#print axioms wind_multi
#print axioms wind_reach
#print axioms loop_far
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

