import LoopMarkedRadiusExact
/-!
# Distinguishing the angular and inverse-temperature terms at fixed physical length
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

def slope (s : Scale l m H) (δ w₁ : ℝ) (d : ℕ+) (μ κ B₀ : ℝ) :=
  fieldRate l d μ κ B₀ (rowFee s δ 1 w₁) * fillUnit l d w₁ +
  copies d * fixed s δ 1 w₁

def cool (s : Scale l m H) (δ w₁ : ℝ) (d : ℕ+) (μ κ B₀ : ℝ) :=
  fieldRate l d μ κ B₀ (rowFee s δ 1 w₁) * (3 * (coefficient d * rowFee s δ 1 w₁)) +
  copies d * (2 * chargeUnit s δ 1 w₁)

def accuracy (s : Scale l m H) (δ w₁ : ℝ) (d : ℕ+) (μ κ B₀ β η : ℝ) :=
  η * slope s δ w₁ d μ κ B₀ + cool s δ w₁ d μ κ B₀ / β

include π₁ e in
lemma charged_price (w₁ μ κ B₀ η H₀ : ℝ) (q : 0 < i) :
    noisePrice n d (η * last d l w₁ i) (rowFee s δ β₀ w₁)
      (3*unitBound l μ κ B₀ (rowFee s δ β₀ w₁) i) H₀ +
    (r*totalBill s δ β₀ w₁ β + r*fixed s δ β₀ w₁*η) =
    n/β₀ * accuracy s δ w₁ d μ κ B₀ β η + 2 * (coefficient d*H₀) := by
  rw [radial_price π₁ n d w₁ μ κ B₀ η H₀ q,radial_bill e,accuracy,slope,cool]
  ring

#print axioms slope
#print axioms cool
#print axioms charged_price
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

