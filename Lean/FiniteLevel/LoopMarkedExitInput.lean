import LoopMarkedExitExact
/-!
# An absolute first-rejection error for the original physical expectation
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

open Combined.Axial
variable (a : ℕ → ℝ)

theorem normalized_error (ok : C.valid) (served : FundedPrefixes C a π₁)
    (p : 0 < i) (z : ℂ) {Z₀ : ℝ} (same : YMCS.Torus.Z N β₀ k = (Z₀:ℂ)) (pos : 0 < Z₀) :
    ‖z * YMCS.Torus.expectation β₀ k C.fn - rescaled C π₁ z Z₀‖ ≤
      ‖z‖ * firstCost a π₁ / Z₀ := by
  have t : YMCS.Torus.expectation β₀ k C.fn =
      markedInput C β₀ k / YMCS.Torus.Z N β₀ k := rfl
  rw [t,same,rescaled,chart_total C π₁ p,← mul_div_assoc,← sub_div,← mul_sub,norm_div,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (first_rejection C π₁ a ok served) (norm_nonneg _)) pos.le

lemma variation_price (f : Comparison.Test M) (Y : Laws M) :
    unsigned f (clip t b i Y.a) ≤ f.variation Y := by
  have z : Integrable (clip t b i Y.a) (prior M) := by
    rw [clip]
    split
    · exact Y.ia
    exact Y.ia.indicator (tube_visible _ _ _)
  exact integral_mono (f.weight z.norm) (f.weight Y.ia.norm)
    (fun V => mul_le_mul_of_nonneg_right (clip_bound _ _ _ _ _) (f.lo V))

#print axioms normalized_error
#print axioms variation_price
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

