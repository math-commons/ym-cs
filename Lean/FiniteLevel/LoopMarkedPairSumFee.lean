import LoopMarkedPairSumRow
/-!
# A common per-row price at every depth in the retained plan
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

def rowFee (s : Scale l m H) (δ β₀ w₁ : ℝ) :=
  2*(price2 s δ + price4 s δ (gain s δ))*((l.val:ℝ)/β₀)*w₁

include π₁ in
lemma row_charge (a : Ready s δ (β/l.val)) (sq : β*ε^2 = l.val) (g : 0 ≤ w₁) :
    2*(price2 s δ * ε^2 * reduced l w₁ i +
       price4 s δ (gain s δ) * ε^4 * reduced l w₁ i) ≤ rowFee s δ β₀ w₁ := by
  have x : 0 ≤ price2 s δ := mul_nonneg (tariff_nn _) (sq_nonneg _)
  have y : 0 ≤ price4 s δ (gain s δ) := by
    have u := fourthScale_nn a.cut (gain_pos s δ).le
    have v := tariff_nn s
    have r := fee_nonneg s a.cut
    unfold price4
    positivity
  have q : ε^2 ≤ 1 := by
    have u := (a.pay sq).1
    unfold gain at u
    nlinarith [mul_nonneg x (sq_nonneg ε)]
  have u : ε^4 ≤ ε^2 := by nlinarith [mul_le_mul_of_nonneg_left q (sq_nonneg ε)]
  have c : ε^2 * reduced l w₁ i = ((l.val:ℝ)/β₀)*w₁ := by
    have pb := (gain_pos _ _).trans_le a.prev.active
    rw [reduced,← π₁.scales,← show β*ε^2 = (l.val:ℝ) from sq]
    field_simp
  have d : 0 ≤ reduced l w₁ i := by unfold reduced; positivity
  rw [rowFee,mul_assoc _ ((l.val:ℝ)/β₀),← c]
  exact (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u y) d))
    zero_le_two).trans (by apply le_of_eq; ring)

#print axioms rowFee
#print axioms row_charge
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

