import CloverShellStationInclusion
/-! A growing standardized radius corresponds to a vanishing physical displacement and exactly the original heat parameter. -/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}


open scoped Matrix.Norms.L2Operator
open Forest (separation)
open Real
variable {V : Field M} {C₀ K S F P : ℝ}


open ScoreRows.Propagation.Assembly.Moving.Retained
variable {E : Branch l M β τ A} {s : Layer t} {n : ℕ}
open YMCS.Marked.Shell.MarkFlow (radius radius_zero radius_nn coreCut)

open Forest (Tall flat NearSpread restored_near coreWindow)
open Comparison
variable {m H α ε D L δ : ℝ} {w : Allowance}

def widthAt (ε F : ℝ) := F^ε * (√F)⁻¹

lemma widthAt_pos (ε : ℝ) (a : 0 < F) : 0 < widthAt ε F := by
  unfold widthAt
  positivity

lemma width_ratio (ε : ℝ) (a : 0 < F) : widthAt ε F / (√F)⁻¹ = F^ε :=
  mul_div_cancel_right₀ _ (inv_pos.mpr (sqrt_pos.mpr a)).ne'

lemma width_zero (h : ε < 1/2) : Tendsto (widthAt ε) atTop (𝓝 0) := by
  have u := tendsto_rpow_atTop (sub_pos.mpr h)
  refine u.inv_tendsto_atTop.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with F f
  rw [Pi.inv_apply,widthAt,Real.rpow_sub f,Real.sqrt_eq_rpow,inv_div,div_eq_mul_inv]

lemma heat_at (τ : ℝ) (h : 0 < F) : heat τ (√F)⁻¹ = F/τ := by
  rw [heat,inv_pow,sq_sqrt h.le,_root_.mul_inv_rev,inv_inv,div_eq_mul_inv]

lemma units_at (l : ℕ+) (h : 0 < F) : (l.val*F) * (√F)⁻¹ ^ 2 = l.val := by
  rw [inv_pow,sq_sqrt h.le,mul_assoc,mul_inv_cancel₀ h.ne',mul_one]

end
end YMCS.Torus.Vacuum.Slice.Continuation
