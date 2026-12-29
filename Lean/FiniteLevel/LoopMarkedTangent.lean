import LoopMarkedBall

/-!
# Two-sided mass inequality by clipping a Gaussian at its boundary height
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric Real
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Conditioned
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3)
    {r a : ℝ} (hr : 0 < r) (ha : 0 < a)

def energy (r : ℝ) := ∫ x in closedBall (0:E) r, ‖x‖^2 * g x ∂μ

lemma centered (r c : ℝ) :
    (∫ x in closedBall (0:E) r, g x - c ∂μ) = YMCS.Conditioned.Z μ r - size μ r * c := by
  rw [integral_sub (YMCS.Triple.finite μ r) (on_ball μ r _ continuous_const),
    YMCS.Conditioned.Z,size,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one]

include hr in
lemma height (s : ℝ) :
    YMCS.Conditioned.Z μ s - size μ s * exp (-(r^2)/2) ≤ YMCS.Conditioned.Z μ r - boundary μ r := by
  let c := exp (-(r^2)/2)
  let f : E → ℝ := fun x => g x - c
  have i (t : ℝ) := (on_ball μ t f (by unfold f g; fun_prop)).integrable_indicator
    measurableSet_closedBall
  unfold boundary
  rw [← centered,← centered,← integral_indicator measurableSet_closedBall,
    ← integral_indicator measurableSet_closedBall]
  refine integral_mono (i s) (i r) (fun x => ?_)
  by_cases h : x ∈ closedBall (0:E) r
  · have q : ‖x‖ ≤ r := by simpa using h
    have w : 0 ≤ f x :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [pow_le_pow_left₀ (norm_nonneg x) q 2]))
    rw [Set.indicator_of_mem h]
    by_cases u : x ∈ closedBall (0:E) s
    · rw [Set.indicator_of_mem u]
    rwa [Set.indicator_of_notMem u]
  have q : r ≤ ‖x‖ := le_of_not_ge (fun t => h (by simpa using t))
  have w : f x ≤ 0 :=
    sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith [pow_le_pow_left₀ hr.le q 2]))
  rw [Set.indicator_of_notMem h]
  by_cases u : x ∈ closedBall (0:E) s
  · rwa [Set.indicator_of_mem u]
  rw [Set.indicator_of_notMem u]

include dim hr ha in
theorem tangent_mass :
    a^3 * (∫ x in closedBall (0:E) r, g (a • x) ∂μ) ≤ YMCS.Conditioned.Z μ r + (a^3-1)*boundary μ r := by
  have h := height μ hr (a*r)
  unfold YMCS.Conditioned.Z at h
  rw [scaled μ dim ha,size_dilation μ dim ha] at h
  unfold boundary at h
  unfold YMCS.Conditioned.Z boundary
  linarith

#print axioms centered
#print axioms height
#print axioms tangent_mass
end YMCS.Torus.WilsonLoop.Marked.Ball
