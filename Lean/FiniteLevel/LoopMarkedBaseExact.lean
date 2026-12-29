import LoopMarkedBaseSum
/-!
# Factoring the residual bill into physical length and a bounded unit rate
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

def noiseUnit (l d : ℕ+) (w₁ μ κ B₀ a₀ G g : ℝ) :=
  13 * coefficient d * (3*constant l μ κ B₀) * G * (fillUnit l d w₁ + 3*(coefficient d*g)) +
    4*coefficient d * Real.exp (-a₀) * G

lemma noise_exact (s : Scale l m H) (δ β₀ : ℝ) (n : ℕ) (d : ℕ+)
    (w₁ μ κ B₀ a₀ : ℝ) (q : 0 < i) :
    noisePrice n d (last d l w₁ i) (rowFee s δ β₀ w₁)
      (3*unitBound l μ κ B₀ (rowFee s δ β₀ w₁) i)
      (2*n*Real.exp (-a₀)*rowFee s δ β₀ w₁) =
    n/β₀ * noiseUnit l d w₁ μ κ B₀ a₀ (rowFee s δ 1 w₁)
      ((l.val:ℝ)^i * rowFee s δ β₀ w₁) := by
  rw [noisePrice,fill_unit _ _ _ q,unitBound,noiseUnit,row_unit s δ β₀ w₁]
  have y : (l.val:ℝ)^i ≠ 0 := by positivity
  field_simp
  ring

include π₁ in
lemma keep_rate (s₁ : 1 ≤ β) (g : 0 ≤ w₁) (d₀ : 0 < δ) :
    (l.val:ℝ)^i * rowFee s δ β₀ w₁ ≤ rowFee s δ 1 w₁ := by
  rw [row_unit s δ β₀ w₁,← π₁.scales,div_mul_eq_div_div,
    mul_div_cancel₀ _ (by positivity : (l.val:ℝ)^i ≠ 0)]
  exact div_le_self (row_nn s d₀ zero_lt_one g) s₁

#print axioms noise_exact
#print axioms keep_rate
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

