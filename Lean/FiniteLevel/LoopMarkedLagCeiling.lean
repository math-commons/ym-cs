import LoopMarkedLagHaar
/-!
# Uniform actual terminal chart envelope including nonzero angles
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

lemma slope_nn {μ κ : ℝ} (s : Scale l m H) (d : ℕ+) (g : 0 ≤ w₁)
    (a : 0 < δ) (q : 0 ≤ B₀) : 0 ≤ slope s δ w₁ d μ κ B₀ := by
  have c := constant_nn q l μ κ
  have r := row_nn s a zero_lt_one g
  have k := coefficient_nn d
  have v := charge_nn d
  have y := gain_pos s δ
  unfold slope fieldRate fillUnit fixed
  positivity

lemma budget_mono {μ κ r₁ : ℝ} {S j : ℕ} (n : ℕ) (s : Scale l m H) (d : ℕ+)
    (g : 0 ≤ w₁) (a : 0 < δ) (q : 0 ≤ B₀) (y : 0 < β₀) (h : r₁ ≤ b) :
    budgetAt n s δ w₁ β₀ β d μ κ B₀ r₁ σ S j ≤
      budgetAt n s δ w₁ β₀ β d μ κ B₀ b σ S j := by
  rw [budgetAt,budgetAt,Real.exp_le_exp,exponent,exponent,accuracy,accuracy]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right h (slope_nn s d g a q)) le_rfl) (by positivity)) le_rfl

#print axioms slope_nn
#print axioms budget_mono
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

