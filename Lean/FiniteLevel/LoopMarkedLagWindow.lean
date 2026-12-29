import LoopMarkedLagAverage
/-!
# From pointwise contact power to uniformly small signed windows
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
variable {l : ℕ+} {m H : ℝ} {n : ℕ}
namespace PairSum
open Panel
open Ink (slot)

variable (s : Scale l m H) (δ w₁ β₀ β : ℝ) (d : ℕ+)
    (μ κ B₀ r₁ σ : ℝ) {S m₁ : ℕ} (f : ℕ → ℂ)
    (u : ∀ j < m₁, ‖f j‖ ≤ budgetAt n s δ w₁ β₀ β d μ κ B₀ r₁ σ S j)
    {θ : ℝ} (lo : 0 ≤ θ) (hi : θ < 1)
    (a : power n s δ w₁ β₀ d ≤ θ) (p : 0 < S) (h : m₁ ≤ S)

def tailMass (θ : ℝ) (S m : ℕ) := ((m:ℝ)/S)^(1-θ) / (1-θ)

include u a h in
lemma window_major {j : ℕ} (x : j < m₁) :
    ‖f j‖ ≤ strength n s δ w₁ β₀ β d μ κ B₀ r₁ σ * (zoom S j)^θ := by
  have z := x.trans_le h
  have b := u j x
  rw [exact_budget _ _ _ _ _ _ _ _ _ _ _ _ z] at b
  exact b.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (zoom_one z) a)
    (Real.exp_pos _).le)

include u lo hi a p h in
theorem window :
    (∑ j ∈ range m₁, ‖f j‖) / S ≤
    strength n s δ w₁ β₀ β d μ κ B₀ r₁ σ * tailMass θ S m₁ := by
  refine (div_le_div_of_nonneg_right (sum_le_sum (s:=range m₁) (fun j y =>
    window_major _ _ _ _ _ _ _ _ _ _ _ f u a h (mem_range.mp y))) (Nat.cast_nonneg _)).trans ?_
  rw [← mul_sum,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (strip_average lo hi p m₁) (Real.exp_pos _).le

#print axioms tailMass
#print axioms window_major
#print axioms window
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

