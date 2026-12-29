import LoopMarkedLagSum
/-!
# Normalized temporal partial sums for every singularity exponent strictly below one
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

include lo hi pos in
theorem strip_average (m : ℕ) :
    (∑ j ∈ range m, (zoom S j)^θ) / S ≤
      ((m:ℝ)/S)^(1-θ) / (1-θ) := by
  have a := strip_sum lo hi S m
  have q : 0 < (S:ℝ) := by exact_mod_cast pos
  have y := sub_pos.mpr hi
  rw [Real.div_rpow (Nat.cast_nonneg _) q.le,
    Real.rpow_sub q,Real.rpow_one,div_div_eq_mul_div,div_right_comm,
    div_le_div_iff_of_pos_right q,le_div_iff₀ y]
  simpa only [mul_comm] using a

def strength (n : ℕ) (s : Scale l m H) (δ w₁ β₀ β : ℝ) (d : ℕ+)
    (μ κ B₀ r σ : ℝ) :=
  Real.exp (exponent n s δ w₁ β₀ β d μ κ B₀ r + loss n s δ w₁ β₀ d * baselineLag σ)

def power (n : ℕ) (s : Scale l m H) (δ w₁ β₀ : ℝ) (d : ℕ+) :=
  2 * loss n s δ w₁ β₀ d

lemma exact_budget (n : ℕ) (s : Scale l m H) (δ w₁ β₀ β : ℝ) (d : ℕ+)
    (μ κ B₀ r σ : ℝ) {S j : ℕ} (x : j < S) :
    budgetAt n s δ w₁ β₀ β d μ κ B₀ r σ S j =
    strength n s δ w₁ β₀ β d μ κ B₀ r σ * (zoom S j) ^ (power n s δ w₁ β₀ d) := by
  rw [budgetAt,strength,zone,Real.rpow_def_of_pos (zero_lt_one.trans_le (zoom_one x)),
    ← Real.exp_add,power]
  congr 1
  ring

#print axioms strip_average
#print axioms strength
#print axioms exact_budget
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

