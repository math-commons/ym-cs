import WSignedOrbit
/-! Pass an additive error through the original signed normalization. -/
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

theorem rescaled_error (a z : ℂ) (c : C.valid) (p : 0 < i) {η Z₀ : ℝ} (w : 0 ≤ η)
    (same : YMCS.Torus.Z N β₀ k = (Z₀:ℂ)) (pos : 0 < Z₀)
    (mass : (∫ Y, ‖J Y‖ ∂prior M) / Z₀ ≤ 4)
    (h : ∀ v : AngleSlot M → ℝ, ‖v‖ ≤ b →
      J (expPoint t v) ≠ 0 ∧ ‖a * rawRatio C π₁ v - z‖ ≤ η) :
    ‖rescaled C π₁ a Z₀ - z‖ ≤ 4*η + ‖z‖ * (accrued 0 π₁ / Z₀) := by
  have y := restrict_error C π₁ a z c p w h
  have u : ‖z * totalIntegral (clip t b i J) - z * (Z₀:ℂ)‖ ≤ ‖z‖ * accrued 0 π₁ := by
    rw [← mul_sub,norm_mul,← same,norm_sub_rev (totalIntegral _)]
    exact mul_le_mul_of_nonneg_left (unmarked_error π₁) (norm_nonneg _)
  have q := div_le_div_of_nonneg_right
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add y u)) pos.le
  rw [add_div,mul_div_assoc,mul_div_assoc] at q
  rw [rescaled,div_sub' (Complex.ofReal_ne_zero.mpr pos.ne'),mul_comm (Z₀:ℂ) z,
    norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
  exact q.trans (add_le_add (by rw [mul_comm 4];exact mul_le_mul_of_nonneg_left mass w) le_rfl)

#print axioms rescaled_error

end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
