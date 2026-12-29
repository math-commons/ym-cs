import LoopMarkedCoverCheap
/-!
# The exponent is at most a predictor cost plus physical perimeter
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
    (p : 0 < β₀) (h : 1 ≤ β)

include e p h g d₀ in
theorem to_ceiling (u : 0 < i) (nn : 0 ≤ η) (a₀ : ℝ)
    (cap : 2 * allowance l d η w₁ μ κ B₀ (rowFee s δ β₀ w₁) i ≤ Real.log d.val) :
    majorizer n d (η * last d l w₁ i) (rowFee s δ β₀ w₁)
      (3*unitBound l μ κ B₀ (rowFee s δ β₀ w₁) i)
      (2*n*Real.exp (-a₀)*rowFee s δ β₀ w₁) +
      (r*totalBill s δ β₀ w₁ β + r*fixed s δ β₀ w₁) ≤
    ceiling n i d s δ w₁ β₀ a₀ η := by
  have z₀ : 0 ≤ last d l w₁ i := mul_nonneg (charge_nn d) (by unfold reduced; positivity)
  have y := capped n d a₀ (mul_nonneg nn z₀) (row_nn s d₀ p g) cap
  refine (add_le_add y (tag_bound e g d₀ p h)).trans ?_
  rw [fill_unit _ _ _ u,row_unit s δ β₀ w₁,ceiling,radiusRate,physicalRate]
  exact le_of_eq (by ring)

#print axioms to_ceiling
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

