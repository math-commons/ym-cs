import LoopMarkedExitMajor
/-!
# Average terminal price for the signed ratio with the same clipping as the exit test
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
variable (f : Field M → ℝ)

def Affordable (t b : ℝ) (J : Field M → ℂ) (f : Field M → ℝ) :=
  IntegrableOn (fun Y => f Y * ‖J Y‖) (tube M t b) (prior M)

theorem average_price (ok : C.valid) (p : 0 < i)
    (h : Major C π₁ f) (w : Affordable t b J f) :
    ‖(Real.exp (selfRate C π₁) : ℂ) * reached C π₁ - totalIntegral (clip t b i J)‖ ≤
      terminalCost t b J f := by
  have r : Integrable (readout C π₁ (Real.exp (selfRate C π₁))) (prior M) :=
    (marked_invariant C π₁ ok).int.const_mul _
  rw [← chart_total C π₁ p,restricted,totalIntegral,clip,if_neg p.ne',
    integral_indicator (tube_visible _ _ _),← integral_sub r.integrableOn
      (invariant π₁).int.integrableOn]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (r.integrableOn.sub (invariant π₁).int.integrableOn).norm w ?_)
  filter_upwards [ae_restrict_mem (μ:=prior M) (tube_visible M t b)] with Y y
  exact major_read C π₁ f ok h y

#print axioms Affordable
#print axioms average_price
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

