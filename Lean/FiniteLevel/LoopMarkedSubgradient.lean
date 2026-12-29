import LoopMarkedTangent

/-!
# A scalar tangent bound for the exact truncated second moment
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

include ha
omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] in
lemma tangent (x : E) :
    g x + (1-a^2)/2 * (‖x‖^2 * g x) ≤ g (a • x) := by
  have y := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((1-a^2)/2 * ‖x‖^2))
    (Real.exp_pos (-(‖x‖^2)/2)).le
  rw [← Real.exp_add] at y
  rw [g,g,norm_smul,Real.norm_of_nonneg ha.le,
    show -((a*‖x‖)^2)/2 = -(‖x‖^2)/2 + (1-a^2)/2 * ‖x‖^2 by ring]
  linarith only [y]

include dim hr in
theorem subgradient :
    (1-a) * (a^3 * (1+a) * energy μ r -
      2*(1+a+a^2)*(YMCS.Conditioned.Z μ r - boundary μ r)) ≤ 0 := by
  have i := on_ball μ r (fun x : E => ‖x‖^2 * g x) (by unfold g; fun_prop)
  have j := on_ball μ r (fun x : E => g (a • x)) (by unfold g; fun_prop)
  have f := YMCS.Triple.finite μ r
  have h := integral_mono (f.add (i.const_mul ((1-a^2)/2))) j (fun x => tangent ha x)
  simp only [Pi.add_apply] at h
  rw [integral_add f (i.const_mul _),integral_const_mul] at h
  have q := (mul_le_mul_of_nonneg_left h (pow_nonneg ha.le 3)).trans (tangent_mass μ dim hr ha)
  unfold energy YMCS.Conditioned.Z
  unfold YMCS.Conditioned.Z at q
  linarith only [q]

#print axioms tangent
#print axioms subgradient
end YMCS.Torus.WilsonLoop.Marked.Ball
