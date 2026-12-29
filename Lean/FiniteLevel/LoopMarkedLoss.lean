import LoopMarkedEnergy

/-!
# Uniform exponential and fourth-order-compatible prices for the clipped loss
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

include hr
lemma bulk : size μ (r/2) * exp (-(r^2)/8) ≤ YMCS.Conditioned.Z μ r := by
  let c := exp (-(r^2)/8)
  have h : ∀ x ∈ closedBall (0:E) (r/2), c ≤ g x := by
    intro x hx
    have t : ‖x‖ ≤ r/2 := by simpa using hx
    apply Real.exp_le_exp.mpr
    linarith [pow_le_pow_left₀ (norm_nonneg _) t 2]
  have a := setIntegral_mono_on (on_ball μ _ (fun _ => c) continuous_const)
    (YMCS.Triple.finite μ (r/2)) measurableSet_closedBall h
  have e := setIntegral_mono_set (YMCS.Triple.finite μ r)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (Filter.Eventually.of_forall (show ∀ x : E, x ∈ closedBall 0 (r/2) → x ∈ closedBall 0 r
      from fun _ hx => closedBall_subset_closedBall (by linarith) hx))
  refine Eq.trans_le ?_ (a.trans e)
  rw [size,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one]

include dim in
theorem loss :
    1 - variance μ r ≤ 8 * exp (-3*r^2/8) := by
  have h := bulk μ hr
  have p : 0 < YMCS.Conditioned.Z μ r := YMCS.Triple.positive μ hr
  have d := size_dilation μ dim (by norm_num : (0:ℝ) < 2) (r/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at d
  rw [variance,sub_sub_cancel,div_le_iff₀ p]
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [boundary,d]
  rw [show -(r^2)/2 = -3*r^2/8 + -(r^2)/8 by ring,exp_add]
  ring

lemma below_one : variance μ r < 1 := by
  have p : 0 < YMCS.Conditioned.Z μ r := YMCS.Triple.positive μ hr
  exact sub_lt_self _ (div_pos (boundary_pos μ hr) p)

include dim in
lemma nonnegative : 0 ≤ variance μ r := by
  have g : 0 ≤ ∫ x, ‖x‖^2 ∂YMCS.Conditioned.law μ r :=
    integral_nonneg (fun _ => sq_nonneg _)
  rw [total_variance μ dim hr] at g
  linarith

include dim in
theorem loss_price : |1 - variance μ r| ≤ 64 / (3*r^2) := by
  rw [abs_of_pos (sub_pos.mpr (below_one μ hr))]
  refine (loss μ dim hr).trans ?_
  rw [show -3*r^2/8 = -(3*r^2/8) by ring,exp_neg,← div_eq_mul_inv]
  rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith [Real.add_one_le_exp (3*r^2/8)]

#print axioms bulk
#print axioms loss
#print axioms below_one
#print axioms nonnegative
#print axioms loss_price
end YMCS.Torus.WilsonLoop.Marked.Ball
