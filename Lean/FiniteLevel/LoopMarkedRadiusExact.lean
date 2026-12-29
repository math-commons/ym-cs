import LoopMarkedRadiusSum
/-!
# Exact radial and interaction costs before dropping the final inverse temperature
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

def fieldRate (l d : ℕ+) (μ κ B₀ G : ℝ) :=
  13 * coefficient d * (3*constant l μ κ B₀) * G

include π₁ in
lemma radial_price (n : ℕ) (d : ℕ+) (w₁ μ κ B₀ η H₀ : ℝ) (q : 0 < i) :
    noisePrice n d (η * last d l w₁ i) (rowFee s δ β₀ w₁)
      (3*unitBound l μ κ B₀ (rowFee s δ β₀ w₁) i) H₀ =
    n/β₀ * (fieldRate l d μ κ B₀ (rowFee s δ 1 w₁) *
      (η * fillUnit l d w₁ + 3 * (coefficient d * rowFee s δ 1 w₁ / β))) +
    2 * (coefficient d*H₀) := by
  have a : (l.val:ℝ)^i * rowFee s δ β₀ w₁ = rowFee s δ 1 w₁ / β := by
    rw [row_unit s δ β₀ w₁,← π₁.scales,div_mul_eq_div_div,
      mul_div_cancel₀ _ (by positivity : (l.val:ℝ)^i ≠ 0)]
  rw [noisePrice,fill_unit _ _ _ q,unitBound,fieldRate,mul_div_assoc (coefficient d),
    ← a,row_unit s δ β₀ w₁]
  have y : (l.val:ℝ)^i ≠ 0 := by positivity
  field_simp

include e in
lemma radial_bill (s : Scale l m H) (δ w₁ β₀ β η : ℝ) :
    (r*totalBill s δ β₀ w₁ β + r*fixed s δ β₀ w₁*η) =
    n/β₀ * (copies d * (2 * chargeUnit s δ 1 w₁ / β + fixed s δ 1 w₁*η)) := by
  obtain ⟨u,y⟩ := bill_unit s δ β₀ w₁
  rw [tag_count e,totalBill,u,y]
  ring

#print axioms radial_price
#print axioms radial_bill
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

