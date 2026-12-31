import ParityStandardDensity
/-!
# The compact triple as the restriction of the standard Gaussian
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset Metric
open scoped Classical RealInnerProductSpace ENNReal
namespace YMCS.Conditioned
open Triple
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {r : ℝ}

theorem raw_restrict (hr : 0 < r) :
    (raw E).restrict (closedBall 0 r) = ENNReal.ofReal (Z (volume : Measure E) r) • law volume r := by
  rw [raw,restrict_withDensity measurableSet_closedBall,law,smul_smul,
    ENNReal.mul_inv_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr
      (show 0 < Z (volume : Measure E) r from positive volume hr)))
      ENNReal.ofReal_ne_top,one_smul]

theorem raw_ball (hr : 0 < r) :
    raw E (closedBall 0 r) = ENNReal.ofReal (Z (volume : Measure E) r) := by
  letI := prob (volume : Measure E) hr
  have h := congrArg (fun m : Measure E => m Set.univ) (raw_restrict hr (E:=E))
  simpa only [Measure.restrict_apply_univ,Measure.smul_apply,smul_eq_mul,measure_univ,
    mul_one] using h

theorem raw_ne_zero : raw E Set.univ ≠ 0 := by
  have h := measure_mono (μ:=raw E) (Set.subset_univ (closedBall (0:E) 1))
  rw [raw_ball zero_lt_one] at h
  exact ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (positive volume zero_lt_one)) h)

theorem std_raw : stdGaussian E = (raw E Set.univ)⁻¹ • raw E := by
  conv_rhs => arg 2; rw [raw_std]
  rw [smul_smul,ENNReal.inv_mul_cancel raw_ne_zero (measure_ne_top _ _),one_smul]

theorem std_restrict (hr : 0 < r) :
    (stdGaussian E).restrict (closedBall 0 r) =
      stdGaussian E (closedBall 0 r) • law volume r := by
  rw [std_raw,Measure.restrict_smul,raw_restrict hr,smul_smul,Measure.smul_apply,
    smul_eq_mul,raw_ball hr]

theorem std_ball_ne_zero (hr : 0 < r) : stdGaussian E (closedBall 0 r) ≠ 0 := by
  rw [std_raw,Measure.smul_apply,smul_eq_mul,raw_ball hr]
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
    (ne_of_gt (ENNReal.ofReal_pos.mpr (positive volume hr)))

#print axioms std_raw
#print axioms std_restrict
#print axioms std_ball_ne_zero
end YMCS.Conditioned
end
