import LoopMarkedExitUnit
import WilsonTwoCharges
/-! Compare a marked tube integral with any constant times the signed tube mass. -/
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

theorem orbit_error (a z : ℂ) (c : C.valid) {Y : Field M} (y : Y ∈ tube M t b)
    {η : ℝ} (h : ∀ v : AngleSlot M → ℝ, ‖v‖ ≤ b →
      J (expPoint t v) ≠ 0 ∧ ‖a * rawRatio C π₁ v - z‖ ≤ η) :
    ‖readout C π₁ a Y - z * J Y‖ ≤ η * ‖J Y‖ := by
  obtain ⟨g,v,w,k⟩ := enter_iff.mp y
  obtain ⟨q,u⟩ := h v (by simpa using w)
  rw [rawRatio,← mul_div_assoc,div_sub' q,mul_comm (J _) z,norm_div,k,(marked_invariant C π₁ c).inv,
    (invariant π₁).inv] at u
  rw [k,(invariant π₁).inv] at q
  exact (div_le_iff₀ (norm_pos_iff.mpr q)).mp u

theorem restrict_error (a z : ℂ) (c : C.valid) (p : 0 < i) {η : ℝ} (w : 0 ≤ η)
    (h : ∀ v : AngleSlot M → ℝ, ‖v‖ ≤ b →
      J (expPoint t v) ≠ 0 ∧ ‖a * rawRatio C π₁ v - z‖ ≤ η) :
    ‖restricted C π₁ a - z * totalIntegral (clip t b i J)‖ ≤ η * (∫ Y, ‖J Y‖ ∂prior M) := by
  have r : Integrable (readout C π₁ a) (prior M) := (marked_invariant C π₁ c).int.const_mul _
  have s := (invariant π₁).int
  rw [restricted,totalIntegral,clip,if_neg p.ne',integral_indicator (tube_visible _ _ _),
    ← integral_const_mul,← integral_sub r.integrableOn (s.const_mul _).integrableOn,
    ← integral_indicator (tube_visible _ _ _),← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    ((r.sub (s.const_mul z)).indicator (tube_visible _ _ _)).norm (s.norm.const_mul η) ?_)
  intro Y
  dsimp only
  by_cases y : Y ∈ tube M t b
  · rw [Set.indicator_of_mem y]
    exact orbit_error C π₁ a z c y h
  rw [Set.indicator_of_notMem y,norm_zero]
  exact mul_nonneg w (norm_nonneg _)

#print axioms restrict_error

end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
