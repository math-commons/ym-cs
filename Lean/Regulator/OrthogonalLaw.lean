import Conditioned

namespace YMCS.Conditioned

open MeasureTheory Metric Real ProbabilityTheory Triple
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

lemma unchanged (R : E ≃ₗᵢ[ℝ] E) : μ.map R = μ := by
  haveI := FiniteDimensional.proper ℝ E
  let c := ENNReal.ofReal |(LinearMap.det R.toLinearEquiv.toLinearMap)⁻¹|
  have e : μ.map R = c • μ :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar μ R.toLinearEquiv.isUnit_det'.ne_zero
  let B := ball (0 : E) 1
  have pre : R ⁻¹' B = B := by ext; simp [B,mem_ball]
  have price : c * μ B = 1 * μ B := by
    rw [← smul_eq_mul,← Measure.smul_apply,← e,Measure.map_apply R.continuous.measurable
      measurableSet_ball,pre,one_mul]
  have k : c = 1 := (ENNReal.mul_left_inj (measure_ball_pos μ 0 zero_lt_one).ne'
    measure_ball_lt_top.ne).mp price
  rw [e,k,one_smul]

theorem rotation (r : ℝ) (R : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving R (law μ r) (law μ r) := by
  have m := R.continuous.measurable
  let ν := μ.restrict (closedBall (0 : E) r)
  have hs : ν.map R = ν := by
    have h := Measure.restrict_map m
      (μ := μ) (s := closedBall (0 : E) r) measurableSet_closedBall
    have pre : R ⁻¹' closedBall (0 : E) r = closedBall 0 r := by
      ext; simp [mem_closedBall]
    rw [unchanged μ R,pre] at h
    exact h.symm
  refine ⟨m,?_⟩
  unfold law
  rw [Measure.map_smul]
  congr 1
  ext s h
  have u := setLIntegral_map (μ := ν) h density_measurable m
  rw [hs] at u
  rw [Measure.map_apply m h,withDensity_apply _ (m h),withDensity_apply _ h]
  simpa [ν,g] using u.symm

theorem rotations {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0 < r)
    (R : ι → E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (fun X i => R i (X i)) (product μ r) (product μ r) := by
  letI := prob μ hr
  exact measurePreserving_pi (fun _ => law μ r) (fun _ => law μ r)
    (f := fun i => R i) fun i => rotation μ r _

end
end YMCS.Conditioned
