import DepthSeries

/-! Absolute high-derivative bound measured in the link sup norm.
It is uniform over depths, histories, couplings, and grid shapes. -/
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

abbrev FormAt (M : Shape) (p : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin p => Vars M) ℝ

def HistoryAt.form (x : HistoryAt l τ M) (p : ℕ) : FormAt M p :=
  iteratedFDeriv ℝ p x.action 0

def sites (M : Shape) := (Fintype.card (Site M) : ℝ)

lemma sites_pos (M : Shape) : 0 < sites M := by
  unfold sites
  positivity

lemma HistoryAt.scale (x : HistoryAt l τ M) {G : Dens M} (ht : 0 < t)
    (h : Describes t x.β x.F G) (v : Fin p → Vars M) :
    iteratedFDeriv ℝ p (SeriesGradient.total G) 0 v =
      ↑(((t^2)⁻¹*t^p) * x.form p v) := by
  let f := fun z => x.action (t • z)
  have g : ContDiffAt ℝ ω f 0 := by
    have a : ContDiffAt ℝ ω x.action (t • (0 : Vars M)) := by
      rw [smul_zero]
      exact Mixed.analytic (Inputs.solved x.live)
    exact a.comp 0 ((enlarge (Vars M) ht).contDiff.contDiffAt)
  have q : SeriesGradient.total G =ᶠ[𝓝 0] ⇑Complex.ofRealCLM ∘ ((t^2)⁻¹ • f) := by
    filter_upwards [h] with z hz
    simpa [normalized,atField,normalizedAction,f,HistoryAt.action,Mixed.value] using hz
  have r : ContDiffAt ℝ ω ((t^2)⁻¹ • f) 0 := contDiffAt_const.smul g
  rw [(q.iteratedFDeriv (𝕜 := ℝ) p).self_of_nhds,
    Complex.ofRealCLM.iteratedFDeriv_comp_left r (by simp),
    iteratedFDeriv_const_smul_apply (g.of_le (by simp))]
  change ↑((t^2)⁻¹ * iteratedFDeriv ℝ p f 0 v) = (_:ℂ)
  unfold f
  rw [scaled_derivative _ ht,← mul_assoc]
  rfl

def PerSite (l : ℕ+) (τ : ℝ) (p : ℕ) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ {M : Shape} (x : HistoryAt l τ M), ‖x.form p‖ ≤ sites M * K

lemma Prices.uniform (ht : 0 < t) (k : 0 ≤ K) (u : Prices l τ t K)
    (hp : 5 ≤ p) : PerSite l τ p := by
  let a := (t^2)⁻¹ * t^p
  have b : 0 < a := by unfold a; positivity
  refine ⟨(p.factorial:ℝ) * K / a,by positivity,?_⟩
  intro M x
  have s := sites_pos M
  obtain ⟨G,h,e⟩ := u x
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  have z := ((iteratedFDeriv ℝ p (SeriesGradient.total G) 0).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (total_bound G e hp) (prod_nonneg fun _ _ => norm_nonneg _))
  rw [x.scale ht h,Complex.norm_real,norm_mul,Real.norm_of_nonneg b.le] at z
  apply le_of_mul_le_mul_left _ b
  refine z.trans_eq ?_
  change sites M * _ * _ = _
  field_simp

theorem high_bounds (ht : 0 < τ) (h : Criterion.UniformDisk l τ) :
    ∀ p, 5 ≤ p → PerSite l τ p := by
  obtain ⟨t,K,i,k,g⟩ := prices ht h
  exact fun _ h => g.uniform i k h

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
