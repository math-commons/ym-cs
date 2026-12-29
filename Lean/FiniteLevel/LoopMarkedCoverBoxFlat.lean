import LoopMarkedCoverBoxPlane
/-!
# Exact l¹ formula for the translated physical grid sites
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

include diff hj hq in
lemma planar_gap {u v r s : ℕ} (hu : u ≤ a) (hv : v ≤ a) (hr : r ≤ a) (hs : s ≤ a) :
    gap (planar x j q u v) (planar x j q r s) =
      ((width1 u r + width1 v s : ℕ) : ℝ) := by
  rw [gap_eq]
  rw [← sum_subset (subset_univ ({j,q}:Finset Axis))]
  · rw [sum_insert (by simpa using diff),sum_singleton,at_first _ _ _ diff,at_first _ _ _ diff,
      at_second _ _ _ diff,at_second _ _ _ diff,small_axis a hj hu hr,small_axis a hq hv hs,
      Nat.cast_add]
  intro z _ h
  simp only [mem_insert,mem_singleton,not_or] at h
  rw [off_plane _ _ _ _ _ _ h.1 h.2,off_plane _ _ _ _ _ _ h.1 h.2]
  simp

#print axioms planar_gap
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

