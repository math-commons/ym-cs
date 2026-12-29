import LoopMarkedFlatCap
import LoopMarkedCoordinate

/-!
# Nonpositive fourth excess at every physical radius, with a sixth-order-compatible price
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)


def kurtosis (r : ℝ) := (∫ x, ‖x‖^4 ∂cube r) - 15*(factor r)^2

include hr

lemma fourth_exact :
    (∫ x, ‖x‖^4 ∂cube r) = 15*factor r - 3*r^2*(1-factor r) := by
  have e := conditional_moment (volume : Measure T) Slice.triple_dim hr 2
  rw [total_variance (volume : Measure T) Slice.triple_dim hr] at e
  norm_num at e
  unfold cube factor
  linarith only [e]

lemma kurtosis_exact :
    kurtosis r = -3*(1-factor r)*(r^2 - 5*factor r) := by
  rw [kurtosis,fourth_exact hr]
  ring

lemma kurtosis_sign : kurtosis r ≤ 0 := by
  have p : 5 * factor r ≤ r^2 := flat_cap (volume : Measure T) Slice.triple_dim hr
  rw [kurtosis_exact hr]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (sub_nonneg.mpr (factor_bounds hr).2.1.le)) (sub_nonneg.mpr p)

theorem kurtosis_price :
    |kurtosis r| ≤ 24*r^2*Real.exp (-3*r^2/8) ∧ |kurtosis r| ≤ 2048/(3*r^2) := by
  obtain ⟨u,v,d,_⟩ := factor_bounds hr
  have e : |kurtosis r| ≤ 24*r^2*Real.exp (-3*r^2/8) := by
    rw [abs_of_nonpos (kurtosis_sign hr),kurtosis_exact hr]
    nlinarith only [mul_le_mul_of_nonneg_left d (sq_nonneg r),
      mul_nonneg u (sub_nonneg.mpr v.le)]
  refine ⟨e,e.trans ?_⟩
  rw [show -3*r^2/8 = -(3*r^2/16+3*r^2/16) by ring,Real.exp_neg,Real.exp_add,
    ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  have y : 3*r^2/16 ≤ Real.exp (3*r^2/16) :=
    le_trans (by linarith : 3*r^2/16 ≤ 3*r^2/16+1) (Real.add_one_le_exp _)
  linarith only [pow_le_pow_left₀ (by positivity) y 2]

#print axioms fourth_exact
#print axioms kurtosis_exact
#print axioms kurtosis_sign
#print axioms kurtosis_price
end YMCS.Torus.WilsonLoop.Marked.Ball
