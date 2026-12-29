import DepthClassical
import DepthTaylor

/-! Taylor representation and convergence on real subcubes for absolute
series with complex values. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
noncomputable section
open Cells Prediction YMCS.Ward.Path Real
open YMCS.AnalyticHistory YMCS.AnalyticHistory.Powers VacuumDensity Mixed
variable {l : ℕ+} {M N : Shape} {τ r Z D t K : ℝ} {p : ℕ}
open YMCS.Variation Mixed.Susceptibility
open Continuation
open Germ YMCS.HighForm.Series YMCS.AbsoluteSeries YMCS.AbsoluteComposition
open YMCS.Evaluation YMCS.MeanSeries YMCS.Degrees YMCS.SeriesGradient
open YMCS.SpatialCost YMCS.ClassicalTail YMCS.RowSubstitution
open YMCS.Variation.Depth

variable {J I : Type} [Fintype J] [Fintype I]

def coeffAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℂ) :
    Terms E := fun k => ((k.factorial:ℝ)⁻¹) • dAt k f

lemma eval_rep (F : Series J) : YMCS.Variation.Depth.Represents (evaluateReal F) (coeffAt (evaluateReal F)) := by
  intro v hv
  have e := (power_eval F).hasSum (y := v)
    (by simpa only [Metric.mem_eball,edist_dist,dist_zero_right,ENNReal.ofReal_lt_one])
  rw [zero_add] at e
  refine e.congr_fun fun n => ?_
  rw [coeffAt,_root_.smul_apply,dAt,← (power_eval F).factorial_smul]
  rw [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (by positivity)]

lemma total_rep (G : I → Series J) :
    YMCS.Variation.Depth.Represents (SeriesGradient.total G) (coeffAt (SeriesGradient.total G)) := by
  intro v hv
  have e := hasSum_sum (s := (univ : Finset I)) (fun j _ => eval_rep (G j) v hv)
  refine e.congr_fun fun n => ?_
  have k (j : I) (_ : j ∈ univ) : ContDiffAt ℝ n (evaluateReal (G j)) 0 :=
    (analytic_eval _ (by simp)).of_le (by simp)
  have d : dAt n (SeriesGradient.total G) = ∑ j, dAt n (evaluateReal (G j)) :=
    iteratedFDeriv_fun_sum_apply k
  simp only [coeffAt,d,
    _root_.smul_apply,_root_.sum_apply,smul_sum]

lemma coeff_budget (G : Dens M) (h : ∀ j, ‖tail G j‖ ≤ K) (hp : 5 ≤ p) :
    ‖coeffAt (SeriesGradient.total G) p‖ ≤ sites M * K := by
  rw [coeffAt,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (total_bound G h hp) (by positivity :
    0 ≤ (p.factorial:ℝ)⁻¹)).trans ?_
  unfold sites
  field_simp
  exact le_rfl

lemma eval_budget (F : Series J) (p : ℕ) :
    ‖coeffAt (evaluateReal F) p‖ ≤ ‖F‖ := by
  have g : ‖dAt p (evaluateReal F)‖ ≤ (p.factorial:ℝ)*‖F‖ := by
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro v
    rw [dAt,(power_eval F).iteratedFDeriv_eq_sum_of_completeSpace]
    refine (norm_sum_le _ _).trans ?_
    have k (σ : Equiv.Perm (Fin p)) :
        ‖analyticForm F p (fun i => v (σ i))‖ ≤ ‖F‖ * ∏ i, ‖v i‖ := by
      refine ((analyticForm F p).le_opNorm _).trans ?_
      rw [Equiv.prod_comp σ (fun i => ‖v i‖)]
      exact mul_le_mul_of_nonneg_right (form_bound _ _) (prod_nonneg fun _ _ => norm_nonneg _)
    refine (sum_le_sum (fun σ _ => k σ)).trans ?_
    rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  rw [coeffAt,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (p.factorial:ℝ)⁻¹)).trans ?_
  rw [inv_mul_cancel_left₀ (by positivity)]

lemma series_cube {c : ℝ} (h : 0 ≤ c) (e : c < 1) (F : ℕ → Series J)
    (b : ∀ i, ‖F i‖ ≤ K) {P : Terms (J → ℝ)}
    (z : ∀ p, Tendsto (fun i => coeffAt (evaluateReal (F i)) p) atTop (𝓝 (P p))) :
    TendstoUniformlyOn (fun i => evaluateReal (F i)) (expansionAt P) atTop
      (Metric.closedBall 0 c) :=
  series_limit (fun i => eval_rep (F i)) z 0 (fun i k _ => (eval_budget _ k).trans (b i)) h e

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
