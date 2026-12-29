import DepthCube

/-! Extract a common subsequence of all the unsymmetrized analytic
forms on a fixed finite alphabet. Recover derivative convergence by
summing over permutations. -/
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

open Metric
open scoped NNReal ENNReal
variable {c : ℝ} {F G : ℕ → Series J}

lemma extract_terms (F G : ℕ → Series J) (a : ∀ i, ‖F i‖ ≤ K) (b : ∀ i, ‖G i‖ ≤ K) :
    ∃ (P Q : Terms (J → ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ k, Tendsto (fun i => analyticForm (F (φ i)) k) atTop (𝓝 (P k))) ∧
      (∀ k, Tendsto (fun i => analyticForm (G (φ i)) k) atTop (𝓝 (Q k))) := by
  let V := fun k => Multi (J → ℝ) ℂ k
  letI : ∀ k, FiniteDimensional ℝ (V k) := fun _ => multi_finite
  letI : ∀ k, ProperSpace (V k) := fun _ => FiniteDimensional.proper ℝ _
  have t := isCompact_pi_infinite (X := V) (s := fun _ => closedBall 0 K)
    (fun _ => isCompact_closedBall _ _)
  let f := fun i => (show Terms (J → ℝ) from analyticForm (F i))
  let g := fun i => (show Terms (J → ℝ) from analyticForm (G i))
  obtain ⟨⟨P,Q⟩,_,φ,u,h⟩ := (t.prod t).tendsto_subseq
    (x := fun i => (f i,g i))
    (fun i => ⟨fun k => by simpa only [mem_closedBall,dist_zero_right] using
      (form_bound (F i) k).trans (a i),fun k => by
        simpa only [mem_closedBall,dist_zero_right] using (form_bound (G i) k).trans (b i)⟩)
  exact ⟨P,Q,φ,u,tendsto_pi_nhds.mp (continuous_fst.continuousAt.tendsto.comp h),
    tendsto_pi_nhds.mp (continuous_snd.continuousAt.tendsto.comp h)⟩

lemma limit_power (P : Terms (J → ℝ)) (b : ∀ k, ‖P k‖ ≤ K) :
    HasFPowerSeriesOnBall (expansionAt P) P 0 1 := by
  refine ⟨?_,one_pos,?_⟩
  · simpa using FormalMultilinearSeries.le_radius_of_bound
      (show FormalMultilinearSeries ℝ (J → ℝ) ℂ from P) K (r := 1) (fun n => by simpa using b n)
  intro u h
  simp only [Metric.mem_eball,edist_dist,dist_zero_right,ENNReal.ofReal_lt_one] at h
  rw [zero_add]
  have y := (summable_geometric_of_lt_one (norm_nonneg _) h).mul_left K
  exact (y.of_norm_bounded (fun n => by
    refine ((P n).le_opNorm _).trans ?_
    rw [prod_const,card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (b n) (by positivity))).hasSum

lemma limit_forms {P : Terms (J → ℝ)} (b : ∀ i, ‖F i‖ ≤ K)
    (s : ∀ k, Tendsto (fun i => analyticForm (F i) k) atTop (𝓝 (P k))) :
    (∀ c, 0 ≤ c → c < 1 → TendstoUniformlyOn (fun i => evaluateReal (F i))
      (expansionAt P) atTop (closedBall 0 c)) ∧
    ∀ k (v : Fin k → J → ℝ), Tendsto (fun i => dAt k (evaluateReal (F i)) v)
      atTop (𝓝 (dAt k (expansionAt P) v)) := by
  have p := limit_power P (K := K) fun k =>
    le_of_tendsto (s k).norm (Eventually.of_forall fun i => (form_bound _ _).trans (b i))
  constructor
  · intro c hc e
    refine series_limit (P := fun i => analyticForm (F i)) ?_ s 0
      (fun i k _ => (form_bound _ _).trans (b i)) hc e
    intro i u hu
    simpa only [zero_add] using (power_eval (F i)).hasSum (y := u)
      (by simpa only [Metric.mem_eball,edist_dist,dist_zero_right,ENNReal.ofReal_lt_one])
  intro k v
  simp only [dAt,(power_eval _).iteratedFDeriv_eq_sum_of_completeSpace,
    p.iteratedFDeriv_eq_sum_of_completeSpace]
  apply tendsto_finsetSum
  intro σ _
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => J → ℝ) ℂ
    (fun i => v (σ i))).continuous.continuousAt.tendsto.comp (s k)
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
