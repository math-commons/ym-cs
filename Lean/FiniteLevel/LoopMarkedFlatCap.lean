import LoopMarkedRecurrence

/-!
# Finite-radius variance comparison to the uniform ball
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


omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma tilted (r : ℝ) (x : E) :
    g x + (1/2)*(‖x‖^2*g x) ≤ exp (-(r^2)/2) + r^2/2 * g x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((‖x‖^2-r^2)/2))
    (Real.exp_pos (-(‖x‖^2)/2)).le
  rw [← exp_add,show -(‖x‖^2)/2+(‖x‖^2-r^2)/2 = -(r^2)/2 by ring] at h
  unfold g
  linarith only [h]

include dim hr in
theorem flat_cap : 5 * variance μ r ≤ r^2 := by
  let z := exp (-(r^2)/2)
  have i := YMCS.Triple.finite μ r
  have j := on_ball μ r (fun x : E => ‖x‖^2 * g x) (by unfold g; fun_prop)
  have b := on_ball μ r (fun _ => z) continuous_const
  have h := integral_mono (i.add (j.const_mul (1/2))) (b.add (i.const_mul (r^2/2)))
    (fun x => tilted r x)
  simp only [Pi.add_apply] at h
  rw [integral_add i (j.const_mul _),integral_add b (i.const_mul _),integral_const_mul,
    integral_const_mul,← energy,identity μ dim hr] at h
  have e : (∫ _x in closedBall (0:E) r, z ∂μ) = boundary μ r := by
    rw [boundary,size,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one]
  rw [e] at h
  have p : 0 < YMCS.Conditioned.Z μ r := YMCS.Triple.positive μ hr
  change YMCS.Conditioned.Z μ r + 1/2*(3*(YMCS.Conditioned.Z μ r - boundary μ r)) ≤
    boundary μ r + r^2/2*YMCS.Conditioned.Z μ r at h
  unfold variance
  field_simp
  linarith only [h]

#print axioms tilted
#print axioms flat_cap
end YMCS.Torus.WilsonLoop.Marked.Ball
