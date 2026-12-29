import LoopMarkedLagOrbit
/-!
# Integrate the signed perimeter-corrected readings with the true terminal Haar law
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

def restricted (a₀ : ℂ) :=
  ∫ Y in tube M t b, readout C π₁ a₀ Y ∂prior M

lemma restricted_major (a₀ : ℂ) {c₀ : ℝ} (n₀ : 0 ≤ c₀)
    (c : C.valid)
    (h : ∀ v : AngleSlot M → ℝ, ‖v‖ ≤ b →
      J (expPoint t v) ≠ 0 ∧ ‖a₀ * rawRatio C π₁ v‖ ≤ c₀) :
    ‖restricted C π₁ a₀‖ ≤ c₀ * (∫ Y, ‖J Y‖ ∂prior M) := by
  have r : Integrable (readout C π₁ a₀) (prior M) :=
    (marked_invariant C π₁ c).int.const_mul _
  rw [restricted,← integral_indicator (tube_visible _ _ _),← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (r.indicator (tube_visible _ _ _)).norm
      ((invariant π₁).int.norm.const_mul c₀) ?_)
  intro Y
  dsimp only
  by_cases g : Y ∈ tube M t b
  · rw [Set.indicator_of_mem g]
    exact on_orbit C π₁ a₀ c g h
  rw [Set.indicator_of_notMem g,norm_zero]
  exact mul_nonneg n₀ (norm_nonneg _)

def rescaled (a₀ : ℂ) (Z₀ : ℝ) := restricted C π₁ a₀ / (Z₀:ℂ)

lemma integrated (a₀ : ℂ) {Z₀ c₀ : ℝ} (p : 0 < Z₀) (n₀ : 0 ≤ c₀)
    (c : C.valid) (paid : (∫ Y, ‖J Y‖ ∂prior M) / Z₀ ≤ 4)
    (h : ∀ v : AngleSlot M → ℝ, ‖v‖ ≤ b →
      J (expPoint t v) ≠ 0 ∧ ‖a₀ * rawRatio C π₁ v‖ ≤ c₀) :
    ‖rescaled C π₁ a₀ Z₀‖ ≤ 4*c₀ := by
  rw [rescaled,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,mul_comm 4]
  exact (div_le_div_of_nonneg_right (restricted_major C π₁ a₀ n₀ c h) p.le).trans
    (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left paid n₀)

#print axioms restricted
#print axioms restricted_major
#print axioms integrated
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

