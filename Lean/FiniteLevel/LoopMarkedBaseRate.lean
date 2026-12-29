import LoopMarkedBaseExact
/-!
# The unit residual cost has no dependence on terminal fields or depth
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

variable {μ κ a₀ η : ℝ} (g : 0 ≤ w₁) (d₀ : 0 < δ)
    (p : 0 < β₀) (h : 1 ≤ β) (b₀ : 0 ≤ B₀) (q : 0 < i)

def excess (s : Scale l m H) (δ w₁ : ℝ) (d : ℕ+) (μ κ B₀ a₀ : ℝ) :=
  noiseUnit l d w₁ μ κ B₀ a₀ (rowFee s δ 1 w₁) (rowFee s δ 1 w₁) + billWeight d s δ w₁

include π₁ g h d₀ b₀ q e in
lemma noise_bound (μ κ a₀ : ℝ) :
    noisePrice n d (last d l w₁ i) (rowFee s δ β₀ w₁)
      (3*unitBound l μ κ B₀ (rowFee s δ β₀ w₁) i)
      (2*n*Real.exp (-a₀)*rowFee s δ β₀ w₁) +
    (r*totalBill s δ β₀ w₁ β + r*fixed s δ β₀ w₁) ≤
    n / β₀ * excess s δ w₁ d μ κ B₀ a₀ := by
  have b := lt_of_lt_of_le zero_lt_one h
  have p₀ : 0 < β₀ := by rw [← π₁.scales]; positivity
  rw [noise_exact _ _ _ _ _ _ _ _ _ _ q,excess,mul_add]
  apply add_le_add _ (tag_bound e g d₀ p₀ h)
  have c := constant_nn b₀ l μ κ
  have f := coefficient_nn d
  have e₁ := row_nn s d₀ zero_lt_one g
  unfold noiseUnit
  gcongr
  exact keep_rate π₁ h g d₀

#print axioms excess
#print axioms noise_bound
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

