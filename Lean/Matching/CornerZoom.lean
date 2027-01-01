import CornerDensity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
/-!
# Zoom near each corner and identify the pointwise limit
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology
namespace YMCS.Terminal.Band.Scale
variable {t : ℝ}

def cut (b : Corner) (t : ℝ) (q : Triple) := jacobian b q / M t (chart b q)^2
def zoom (b : Corner) (t : ℝ) (x : Triple) := central.indicator (cut b t) (t⁻¹ • x)
def localLimit (b : Corner) (x : Triple) := jacobian b 0 / ((A b 0)^2 + sq x)^2

lemma central_mem : central ∈ 𝓝 (0:Triple) := by
  rw [central,← Set.pi_univ_Icc]
  exact set_pi_mem_nhds Set.finite_univ (fun _ _ => Icc_mem_nhds
    (neg_lt_zero.mpr (half_pos pi_pos)) (half_pos pi_pos))

lemma zoom_meas (b : Corner) (ht : 0 < t) : Measurable (zoom b t) := by
  have h : Continuous (cut b t) := by
    change Continuous (fun q => cut b t q)
    simp only [cut,M_chart]
    exact (jac_cont b).div (by have := A_cont b; unfold B sq sine; fun_prop)
      (fun q => by rw [← M_chart]; exact (pow_pos (positive _ ht) _).ne')
  exact (h.measurable.indicator (show MeasurableSet central from measurableSet_Icc)).comp
    (show Measurable (fun x : Triple => t⁻¹ • x) by fun_prop)

lemma zoom_integral (b : Corner) (ht : 0 < t) :
    (∫ x, zoom b t x) = ∫ q, density t (chart b q) ∂base := by
  rw [show zoom b t = fun x => central.indicator (cut b t) (t⁻¹ • x) from rfl,
    Measure.integral_comp_inv_smul_of_nonneg _ _ ht.le,integral_indicator
      (show MeasurableSet central from measurableSet_Icc),smul_eq_mul,← integral_const_mul]
  simp only [Module.finrank_pi,Fintype.card_fin,cut,jacobian,base,density,mul_div_assoc]

lemma scale_sine (x : ℝ) :
    Tendsto (fun t : ℝ => t * sin (t⁻¹*x)) atTop (𝓝 x) := by
  have e : Tendsto (fun t : ℝ => t⁻¹*x) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.mul_const x
  have r := (continuous_sinc.continuousAt.tendsto.comp e).mul_const x
  rw [sinc_zero,one_mul] at r
  refine r.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [Function.comp_apply,sinc]
  split
  · rename_i h
    have : x = 0 := (mul_eq_zero.mp h).resolve_left (inv_ne_zero ht.ne')
    simp [this]
  · rename_i h
    have hx : x ≠ 0 := right_ne_zero_of_mul h
    field_simp

lemma scale_B (x : Triple) : Tendsto (fun t : ℝ => t^2 * B (t⁻¹ • x)) atTop (𝓝 (sq x)) := by
  simpa only [B,sq,sine,Pi.smul_apply,smul_eq_mul,mul_add,mul_pow] using!
    (((scale_sine (x 0)).pow 2).add ((scale_sine (x 1)).pow 2)).add ((scale_sine (x 2)).pow 2)

theorem zoom_limit (b : Corner) (x : Triple) :
    Tendsto (fun t => zoom b t x) atTop (𝓝 (localLimit b x)) := by
  have p : Tendsto (fun t : ℝ => t⁻¹ • x) atTop (𝓝 (0:Triple)) := by
    simpa using (show Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) from tendsto_inv_atTop_zero).smul_const x
  have h : 0 < |A b 0| := zero_lt_one.trans_le (A_large b)
  have g : 0 < (A b 0)^2 + sq x := add_pos_of_pos_of_nonneg
    (sq_pos_of_ne_zero (abs_pos.mp h)) (sq_nn _)
  have c := ((jac_cont b).continuousAt.tendsto.comp p).div
    (((((A_cont b).continuousAt.tendsto.comp p).pow 2).add (scale_B x)).pow 2)
    (by exact (pow_pos g 2).ne')
  refine c.congr' ?_
  filter_upwards [p.eventually central_mem] with t ht
  change t⁻¹ • x ∈ central at ht
  rw [zoom,Set.indicator_of_mem ht,cut,M_chart]
  rfl

#print axioms zoom_limit
#print axioms zoom_integral

end YMCS.Terminal.Band.Scale
end
