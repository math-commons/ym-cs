import CornerMajorant
/-!
# The Wilson bubble has slope 1/π in the determinant convention
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology
namespace YMCS.Terminal.Band.Scale
variable {t : ℝ}

lemma rescale (b : Corner) (x : Triple) :
    localLimit b x = (jacobian b 0 / |A b 0|^4) * profile (|A b 0|⁻¹ • x) := by
  have p := zero_lt_one.trans_le (A_large b)
  have d : sq (|A b 0|⁻¹ • x) = sq x / |A b 0|^2 := by
    simp only [sq,Pi.smul_apply,smul_eq_mul,mul_pow,inv_pow,div_eq_mul_inv]
    ring
  rw [localLimit,profile,d,← sq_abs (A b 0)]
  have e : 1 + sq x / |A b 0|^2 = (|A b 0|^2 + sq x) / |A b 0|^2 := by field_simp
  rw [e,div_pow]
  field_simp

lemma local_integral (b : Corner) :
    (∫ x, localLimit b x) = charge b * π^2 := by
  have p := zero_lt_one.trans_le (A_large b)
  simp_rw [rescale]
  rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg _ _ p.le,
    profile_value,smul_eq_mul,Module.finrank_pi,Fintype.card_fin,charge]
  field_simp

theorem degree_integral : (∫ q, radial q ∂measureBox) = -2 * π^2 := by
  have h := tendsto_finsetSum (s:=univ) (fun b (_ : b ∈ (univ : Finset Corner)) =>
    corner_limit b)
  simp_rw [local_integral,← sum_mul,charge_sum] at h
  have c : Tendsto (fun _ : ℝ => ∫ q, radial q ∂measureBox) atTop (𝓝 (-2*π^2)) := by
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [← total_corners ht,invariant ht]
  exact tendsto_nhds_unique tendsto_const_nhds c

theorem slope_value : SlopeSign.slope = 1 / π := by
  rw [SlopeSign.slope,degree_integral]
  field_simp
  ring

#print axioms degree_integral
#print axioms slope_value

end YMCS.Terminal.Band.Scale
end
