import DepthGerm

/-! A derivative of order p only sees the degree-p part. Use the sum
over permutations to keep a dimension-free operator norm estimate. -/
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

variable {J : Type} [Fintype J]

lemma form_bound (F : Series J) (p : ℕ) : ‖analyticForm F p‖ ≤ ‖F‖ := by
  have h := absolute F
  exact (tsum_of_norm_bounded (h.1.subtype (· ∈ fiber J p)).hasSum
    (fun m => mono_norm F m.val (n := p) m.property)).trans
    ((h.1.tsum_subtype_le _ _ (fun _ => norm_nonneg _)).trans h.2)

lemma form_high (F : Series J) (hp : 5 ≤ p) :
    analyticForm F p = analyticForm (fromDegree 5 F) p := by
  unfold analyticForm
  refine tsum_congr fun m => ?_
  have h : 5 ≤ deg m.val := by rw [show deg m.val = p from m.property]; exact hp
  simp only [mono,fromDegree,select_entry,if_pos h]

lemma eval_bound (F : Series J) (hp : 5 ≤ p) :
    ‖iteratedFDeriv ℝ p (evaluateReal F) 0‖ ≤ (p.factorial:ℝ) * ‖fromDegree 5 F‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  rw [(power_eval F).iteratedFDeriv_eq_sum_of_completeSpace,form_high F hp]
  refine (norm_sum_le _ _).trans ?_
  let a := ∏ i, ‖v i‖
  have k (σ : Equiv.Perm (Fin p)) :
      ‖analyticForm (fromDegree 5 F) p (fun i => v (σ i))‖ ≤ ‖fromDegree 5 F‖ * a := by
    refine ((analyticForm (fromDegree 5 F) p).le_opNorm _).trans ?_
    rw [Equiv.prod_comp σ (fun i => ‖v i‖)]
    exact mul_le_mul_of_nonneg_right (form_bound _ _) (prod_nonneg fun _ _ => norm_nonneg _)
  refine (sum_le_sum (fun σ _ => k σ)).trans ?_
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]

lemma total_bound (G : Dens M) (h : ∀ j, ‖tail G j‖ ≤ K) (hp : 5 ≤ p) :
    ‖iteratedFDeriv ℝ p (SeriesGradient.total G) 0‖ ≤
      (Fintype.card (Site M):ℝ) * (p.factorial * K) := by
  have c (j : Site M) (_ : j ∈ univ) : ContDiffAt ℝ p (evaluateReal (G j)) 0 :=
    (analytic_eval _ (by simp)).of_le (by simp)
  unfold SeriesGradient.total
  rw [iteratedFDeriv_fun_sum_apply c]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun j _ => (eval_bound (G j) hp).trans
    (mul_le_mul_of_nonneg_left (h j) (by positivity))).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]

def enlarge (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℝ} (ht : 0 < t) :
    E ≃L[ℝ] E where
  toFun u := t • u
  invFun u := t⁻¹ • u
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _
  left_inv u := inv_smul_smul₀ ht.ne' u
  right_inv u := smul_inv_smul₀ ht.ne' u
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

lemma scaled_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (ht : 0 < t) (v : Fin p → E) :
    iteratedFDeriv ℝ p (fun z => f (t • z)) 0 v =
      t^p * iteratedFDeriv ℝ p f 0 v := by
  have e := (enlarge E ht).iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
    (x := 0) (Set.mem_univ _) p
  rw [Set.preimage_univ,iteratedFDerivWithin_univ,iteratedFDerivWithin_univ,map_zero] at e
  change iteratedFDeriv ℝ p (f ∘ enlarge E ht) 0 v = _
  rw [e]
  change iteratedFDeriv ℝ p f 0 (fun i => t • v i) = _
  rw [ContinuousMultilinearMap.map_smul_univ _ (fun _ => t) v,prod_const,card_univ,
    Fintype.card_fin,smul_eq_mul]

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
