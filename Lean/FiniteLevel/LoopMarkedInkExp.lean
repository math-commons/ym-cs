import LoopMarkedInkScheme
/-!
# Exponential cost in the full absolute tag series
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

namespace Ink
variable {r : ℕ} {M : Shape}
    (F : Series (Fin r)) (X Y : Fin r → Series (Fin r))
    (T K : Series (Var M r))

open NormedSpace
open scoped Nat

lemma term_bound (n : ℕ) :
    ‖(n !⁻¹ : ℝ) • F^n‖ ≤ (n !⁻¹ : ℝ) • ‖F‖^n := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (n !⁻¹ : ℝ)),smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le F n) (by positivity)

lemma exp_norm : ‖exp F‖ ≤ Real.exp ‖F‖ := by
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum ℝ,NormedSpace.exp_eq_tsum ℝ]
  exact (norm_tsum_le_tsum_norm (norm_expSeries_summable' (𝕂:=ℝ) F)).trans
    ((norm_expSeries_summable' (𝕂:=ℝ) F).tsum_le_tsum (term_bound F)
      (expSeries_summable' (𝕂:=ℝ) ‖F‖))

lemma exp_rest : ‖exp F - 1‖ ≤ Real.exp ‖F‖ - 1 := by
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum ℝ,NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  rw [(expSeries_summable' (𝕂:=ℝ) F).tsum_eq_zero_add,(expSeries_summable' (𝕂:=ℝ) ‖F‖).tsum_eq_zero_add]
  simp only [Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,one_smul,add_sub_cancel_left]
  have a := (norm_expSeries_summable' (𝕂:=ℝ) F).comp_injective Nat.succ_injective
  have c := (expSeries_summable' (𝕂:=ℝ) ‖F‖).comp_injective Nat.succ_injective
  exact (norm_tsum_le_tsum_norm a).trans (a.tsum_le_tsum (fun n => term_bound F (n+1)) c)

#print axioms exp_norm
#print axioms exp_rest
end Ink
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
