import LoopMarkedLagSquare
/-!
# Power-law sums with a uniform first-cell estimate from weighted arithmetic and geometric means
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

variable {θ : ℝ} (lo : 0 ≤ θ) (hi : θ < 1)
    {S : ℕ} (pos : 0 < S)

include lo hi in
lemma strip_increment (j : ℕ) :
    (1-θ)/(j+1:ℝ)^θ ≤ (j+1:ℝ)^(1-θ) - (j:ℝ)^(1-θ) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hi.le) lo
    (Nat.cast_nonneg (α:=ℝ) j) (show 0 ≤ (j+1:ℝ) by positivity) (by ring)
  rw [Real.rpow_sub (by positivity : (0:ℝ)<j+1) 1 θ,Real.rpow_one,
    le_sub_comm,← sub_div,le_div_iff₀ (by positivity)]
  linarith only [h]

include lo hi in
lemma strip_sum (S m : ℕ) :
    (1-θ) * (∑ j ∈ range m, (zoom S j)^θ) ≤ (S:ℝ)^θ * (m:ℝ)^(1-θ) := by
  induction m with
  | zero =>
    rw [sum_range_zero,mul_zero,Nat.cast_zero,Real.zero_rpow (sub_ne_zero.mpr hi.ne'),
      mul_zero]
  | succ j ih =>
    rw [sum_range_succ,mul_add,Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_left (strip_increment lo hi j)
      (Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) S) θ)
    rw [zoom,Real.div_rpow (Nat.cast_nonneg _) (by positivity)]
    rw [mul_sub] at h
    rw [← mul_div_assoc (1-θ) ((S:ℝ)^θ),mul_comm (1-θ) ((S:ℝ)^θ),mul_div_assoc ((S:ℝ)^θ)]
    linarith only [h,ih]

#print axioms strip_increment
#print axioms strip_sum
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

