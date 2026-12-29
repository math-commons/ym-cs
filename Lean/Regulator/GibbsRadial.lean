import GibbsShell
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {R : ℝ}

def ballZ (μ : Measure E) (s : ℝ) (f : E → ℝ) :=
  ∫ x in closedBall (0:E) s, radial f x ∂μ

lemma ball_mono (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ}
    (c : Continuous f) {s : ℝ} (h : s ≤ R) :
    ballZ μ s f ≤ ballZ μ R f := by
  letI := FiniteDimensional.proper ℝ E
  have d : Continuous (radial f) := by unfold radial; fun_prop
  exact setIntegral_mono_set (d.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    (Eventually.of_forall fun _ => (exp_pos _).le) (Eventually.of_forall
      (fun _ a => closedBall_subset_closedBall h a))

theorem shell (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3)
    {f : E → ℝ} (c : Continuous f) (b : Slow R f) {s : ℝ} (r : 0 < R)
    (l : R/2 ≤ s) (u : s ≤ R) :
    ballZ μ R f ≤ exp (128/R^2)*ballZ μ s f := by
  letI := FiniteDimensional.proper ℝ E
  let B := closedBall (0:E) R
  let C := closedBall (0:E) s
  let g (x : E) := (16/R^2)*radial f ((2:ℝ)⁻¹ • x)
  have d : Continuous (radial f) := by unfold radial; fun_prop
  have j : Continuous g := by unfold g; fun_prop
  have p : IntegrableOn (radial f) B μ :=
    d.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have t : IntegrableOn g B μ :=
    j.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have y : ballZ μ R f ≤ ∫ x in B, C.indicator (radial f) x + g x ∂μ := by
    apply integral_mono_ae p ((Integrable.indicator p measurableSet_closedBall).add t)
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    change radial f x ≤ C.indicator (radial f) x + g x
    by_cases e : x ∈ C
    · rw [Set.indicator_of_mem e]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (exp_pos _).le)
    rw [Set.indicator_of_notMem e,zero_add]
    apply shell_point r b hx
    exact l.trans (le_of_not_ge (fun w => e (by simpa [C] using w)))
  rw [integral_add (Integrable.indicator p measurableSet_closedBall) t,
    setIntegral_indicator measurableSet_closedBall,Set.inter_eq_right.mpr
      (closedBall_subset_closedBall u)] at y
  unfold g B at y
  rw [integral_const_mul,half μ dim] at y
  refine y.trans ?_
  have w := mul_le_mul_of_nonneg_left (ball_mono μ c l) (show 0 ≤ 128/R^2 by positivity)
  have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (128/R^2))
    (show 0 ≤ ballZ μ s f from integral_nonneg (fun _ => (exp_pos _).le))
  change ballZ μ s f + (16/R^2)*(8*ballZ μ (R/2) f) ≤ _
  rw [← mul_assoc,show 16/R^2*8 = 128/R^2 by ring]
  linarith only [w,e]

end YMCS.Gibbs
end
