import PlanarEnvelope
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
/-!
# The two radial moments are equal after normalization
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real MeasureTheory
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Planar
variable {D N n i j : ℕ}

abbrev E2 := EuclideanSpace ℝ (Fin 2)

lemma major_int : Integrable major := by
  have u : Integrable (fun x : Plane => exp (-(1/8)*‖x‖)) := by
    rw [integrable_fun_norm_addHaar (MeasureTheory.volume : Measure Plane) (f:=fun r => exp (-(1/8)*r))]
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1:ℝ)<1)
      (le_refl (1:ℝ)) (by norm_num : (0:ℝ)<1/8)
  exact u.const_mul _

lemma gamma_moment (k : ℕ) :
    (∫ r in Set.Ioi (0:ℝ), r^k * exp (-(2*π*r))) = (1/(2*π))^(k+1) * k.factorial := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (by positivity : 0 < (k:ℝ)+1) (by positivity : 0 < 2*π)
  rw [Real.Gamma_nat_eq_factorial,add_sub_cancel_right,← Nat.cast_add_one,Real.rpow_natCast] at h
  simpa using h

theorem radial_line (b : Bool) :
    (∫ r in Set.Ioi (0:ℝ), r * target b (2*π*r)) = 1 / (8*π^2) := by
  cases b
  · have e (r : ℝ) : r * target false (2*π*r) = (π/2)*(r^2 * exp (-(2*π*r))) := by
      simp [target]
      ring
    simp_rw [e]
    rw [integral_const_mul,gamma_moment]
    norm_num
    field_simp
    ring
  · have e (r : ℝ) : r * target true (2*π*r) = (1/2)*(r^1 * exp (-(2*π*r))) := by
      simp [target]
      ring
    simp_rw [e]
    rw [integral_const_mul,gamma_moment]
    norm_num
    field_simp
    norm_num

theorem target_value (b : Bool) :
    (∫ x, target b (R x)) = 1/(4*π) := by
  have h : (∫ x : E2, target b (2*π*‖x‖)) = 1/(4*π) := by
    rw [integral_fun_norm_addHaar _ (fun r => target b (2*π*r))]
    norm_num [Measure.real, ENNReal.toReal_ofReal pi_pos.le,radial_line]
    field_simp
    norm_num
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding] at h
  simpa only [R,base,EuclideanSpace.norm_eq,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs,
    PiLp.toLp_apply] using h

theorem line_integral (b : Bool) :
    Tendsto (fun a => ∫ x, plane b a x) atTop (𝓝 (1/(4*π))) := by
  rw [← target_value b]
  apply tendsto_integral_filter_of_dominated_convergence major
    (Eventually.of_forall (fun a => (step_meas _ _ _).aestronglyMeasurable))
    ((plane_bound b).mono fun _ h => ae_of_all _ h) major_int
  have v : ∀ᵐ x : Plane, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [v] with x hx using plane_limit b hx

#print axioms target_value
#print axioms line_integral

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Planar
end
