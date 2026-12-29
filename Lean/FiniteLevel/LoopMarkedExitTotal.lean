import LoopMarkedExitSet
/-!
# An unrestricted tilted expectation from three unmarked prices and stationary control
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
variable {D η : ℝ} {bad : Set (Field M)} {price : ℝ → ℝ}

variable {step Z₀ : ℝ} (ok : C.valid) (u : 0 < i)
    (same : YMCS.Torus.Z N β₀ k = (Z₀:ℂ)) (pos : 0 < Z₀)
    (mass : (∫ Y, ‖J Y‖ ∂prior M) / Z₀ ≤ 4)
    (paid : matched C step D π₁)
    (a : AngularBound C π₁ price D) (h : Calm C π₁ price bad η)
    (p : 0 ≤ η) (meas₀ : MeasurableSet bad)

include ok u same pos mass paid a h p meas₀ in
theorem actual_response :
    ‖(Real.exp (selfRate C π₁) : ℂ) * YMCS.Torus.expectation β₀ k C.fn - 1‖ ≤
      Real.exp D * (accrued step π₁ / Z₀) + 4*η +
        (Real.exp D + 1) * (badMass bad J / Z₀) + accrued 0 π₁ / Z₀ := by
  obtain ⟨w,r⟩ := price_set π₁ D p meas₀
  have q := towards_one C π₁ ok u same pos paid (major_of_calm C π₁ a h p) w
  refine q.trans ((div_le_div_of_nonneg_right (add_le_add (add_le_add le_rfl r) le_rfl)
    pos.le).trans ?_)
  have k := mul_le_mul_of_nonneg_left mass p
  rw [← mul_div_assoc] at k
  simp only [add_div,← mul_div_assoc]
  linarith only [k]

#print axioms actual_response
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

