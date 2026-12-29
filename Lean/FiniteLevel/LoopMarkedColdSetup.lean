import LoopMarkedLagIntegral
/-!
# A common setup constant buying the time power and the angle exponent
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

variable {μ κ θ : ℝ} (g : 0 ≤ w₁) (b₀ : 0 ≤ B₀) (dl : 0 < δ)
    (u₀ : 0 < β₀) (h : 1 ≤ β) (c : b ≤ 1) (v : 0 ≤ σ)

def coldFee (s : Scale l m H) (δ w₁ : ℝ) (d : ℕ+) (μ κ B₀ σ : ℝ) :=
  |slope s δ w₁ d μ κ B₀| + |cool s δ w₁ d μ κ B₀| +
    |interaction s δ w₁ d * baselineLag σ| + 2*|interaction s δ w₁ d|

lemma cold_nn (s : Scale l m H) (δ w₁ : ℝ) (d : ℕ+) (μ κ B₀ σ : ℝ) :
    0 ≤ coldFee s δ w₁ d μ κ B₀ σ := by unfold coldFee; positivity

include g dl h c b₀ u₀ in
lemma cold_rate (n : ℕ) (d : ℕ+) :
    exponent n s δ w₁ β₀ β d μ κ B₀ b + loss n s δ w₁ β₀ d * baselineLag σ ≤
      n/β₀ * coldFee s δ w₁ d μ κ B₀ σ := by
  rw [exponent,loss,mul_assoc (_ / _),← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [accuracy,coldFee]
  have f := slope_nn (μ:=μ) (κ:=κ) s d g dl b₀
  have a := mul_le_of_le_one_left f c
  have x := le_abs_self (interaction s δ w₁ d * baselineLag σ)
  have k := div_le_self (abs_nonneg (cool s δ w₁ d μ κ B₀)) h
  have z := le_abs_self (cool s δ w₁ d μ κ B₀ / β)
  rw [abs_div,abs_of_pos (zero_lt_one.trans_le h)] at z
  have y := z.trans k
  exact le_trans (add_le_add (add_le_add (a.trans (le_abs_self _)) y) x)
    (le_add_of_nonneg_right (by positivity))

include u₀ in
lemma cold_power (n : ℕ) (d : ℕ+) :
    power n s δ w₁ β₀ d ≤ n/β₀ * coldFee s δ w₁ d μ κ B₀ σ := by
  rw [power,loss,mul_left_comm,coldFee]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two).trans
      (le_add_of_nonneg_left (by positivity))) (by positivity)

#print axioms cold_nn
#print axioms cold_rate
#print axioms cold_power
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

