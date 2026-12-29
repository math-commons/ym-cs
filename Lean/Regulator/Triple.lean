import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
/-!
The one-owner integral in Chapters 3 and 5. The ball radius can be
arbitrarily small. No asymptotic replacement by an uncut law is needed.
-/

open MeasureTheory Metric Real
namespace YMCS.Triple

noncomputable section

def envelope (s : ℝ) : ℝ := (max 1 s)^6 * exp ((max 1 s)^2/4)

theorem point (s : ℝ) : envelope s ≤ 3072 * exp (3*s^2/8) := by
  unfold envelope
  rcases le_total s 1 with h | h
  · rw [max_eq_left h, one_pow, one_mul, one_pow]
    have b := exp_bound_div_one_sub_of_interval
      (x := 1/4) (by norm_num) (by norm_num)
    linarith [one_le_exp (show 0 ≤ 3*s^2/8 by positivity)]
  · rw [max_eq_right h]
    have h3 := pow_div_factorial_le_exp (s^2/8) (by positivity) 3
    norm_num [Nat.factorial] at h3
    rw [show 3*s^2/8 = s^2/8+s^2/4 by ring, exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [h3]) (exp_pos _).le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

def g (x : E) := exp (-(‖x‖^2)/2)

theorem finite (R : ℝ) : IntegrableOn g (closedBall (0 : E) R) μ := by
  letI := FiniteDimensional.proper ℝ E
  apply ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
  unfold g
  fun_prop

theorem positive {R : ℝ} (hr : 0 < R) :
    0 < ∫ x in closedBall (0 : E) R, g x ∂μ := by
  have pos : 0 ≤ᵐ[μ.restrict (closedBall (0 : E) R)] (g (E := E)) :=
    Filter.Eventually.of_forall fun _ => (exp_pos _).le
  have ha : Function.support (g (E := E)) = Set.univ :=
    Set.eq_univ_of_forall fun _ => (exp_pos _).ne'
  rw [setIntegral_pos_iff_support_of_nonneg_ae pos (finite μ R), ha, Set.univ_inter]
  exact measure_closedBall_pos μ 0 hr

theorem scale (dim : Module.finrank ℝ E = 3) (R : ℝ) :
    (∫ x in closedBall (0 : E) R, exp (-(‖x‖^2)/8) ∂μ) =
      8 * ∫ x in closedBall (0 : E) (R/2), g x ∂μ := by
  let f := (closedBall (0 : E) (R/2)).indicator (g (E := E))
  have eq : (closedBall (0 : E) R).indicator (fun x => exp (-(‖x‖^2)/8)) =
      fun x => f ((2 : ℝ)⁻¹ • x) := by
    funext x
    have inBall : (2 : ℝ)⁻¹ • x ∈ closedBall (0 : E) (R/2) ↔
        x ∈ closedBall (0 : E) R := by
      rw [mem_closedBall, mem_closedBall, dist_zero_right, dist_zero_right,
        norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
      constructor <;> intro h <;> linarith
    unfold f
    by_cases hx : x ∈ closedBall (0 : E) R
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (inBall.mpr hx)]
      unfold g
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
      ring_nf
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt inBall.mp hx)]
  rw [← integral_indicator measurableSet_closedBall, eq,
    Measure.integral_comp_inv_smul_of_nonneg μ f (by norm_num : 0 ≤ (2 : ℝ)), dim]
  unfold f
  rw [integral_indicator measurableSet_closedBall, smul_eq_mul]
  norm_num

/-- Conditional bound on any positive-radius ball. The integrand is
allowed to depend on the cutoff radius. -/
theorem average (dim : Module.finrank ℝ E = 3) {R C : ℝ}
    (hr : 0 < R) (hc : 0 ≤ C) (f : E → ℝ)
    (nonneg : ∀ x, 0 ≤ f x)
    (dom : ∀ x ∈ closedBall (0 : E) R, f x ≤ C * envelope ‖x‖) :
    (∫ x in closedBall (0 : E) R, f x * g x ∂μ) /
      (∫ x in closedBall (0 : E) R, g x ∂μ) ≤ 24576 * C := by
  letI := FiniteDimensional.proper ℝ E
  rw [div_le_iff₀ (positive μ hr)]
  have h : IntegrableOn (fun x : E => C * 3072 * exp (-(‖x‖^2)/8))
      (closedBall (0 : E) R) μ := by
    apply ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
    fun_prop
  have comp : (∫ x in closedBall (0 : E) R, f x * g x ∂μ) ≤
       ∫ x in closedBall (0 : E) R, C * 3072 * exp (-(‖x‖^2)/8) ∂μ := by
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
      mul_nonneg (nonneg x) (exp_pos _).le) h
    filter_upwards [ae_restrict_mem (μ := μ) measurableSet_closedBall] with x hx
    have up := (dom x hx).trans (mul_le_mul_of_nonneg_left (point ‖x‖) hc)
    refine (mul_le_mul_of_nonneg_right up (show 0 ≤ g x from (exp_pos _).le)).trans_eq ?_
    unfold g
    rw [← mul_assoc, mul_assoc (C*3072), ← exp_add]
    ring_nf
  rw [integral_const_mul, scale μ dim] at comp
  have half : closedBall (0 : E) (R/2) ⊆ closedBall 0 R :=
    closedBall_subset_closedBall (by linarith)
  have mono := setIntegral_mono_set (s := closedBall (0 : E) (R/2)) (finite μ R)
    (Filter.Eventually.of_forall fun _ => (exp_pos _).le)
    (Filter.Eventually.of_forall fun _ h => half h)
  exact comp.trans (by linarith only [mul_le_mul_of_nonneg_left mono hc])

theorem list_point {q a z : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) (small : a ≤ 2⁻¹)
    (cap : z ≤ q^2/4) :
    a*q^3 + a^2*q^4 + a^2*q^6*exp z ≤ 2*a*(q^6*exp (q^2/4)) := by
  have e1 : 1 ≤ exp (q^2/4) := one_le_exp (by positivity)
  have q0 : 0 ≤ q := by linarith
  have e3 := (pow_le_pow_right₀ hq (show 3 ≤ 6 by decide)).trans
    (le_mul_of_one_le_right (pow_nonneg q0 6) e1)
  have e4 := (pow_le_pow_right₀ hq (show 4 ≤ 6 by decide)).trans
    (le_mul_of_one_le_right (pow_nonneg q0 6) e1)
  have e6 := mul_le_mul_of_nonneg_left (exp_le_exp.mpr cap)
    (show 0 ≤ a^2*q^6 by positivity)
  have c : a + a^2 + a^2 ≤ 2*a := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left e3 ha, mul_le_mul_of_nonneg_left e4 (sq_nonneg a),
    e6, mul_le_mul_of_nonneg_right c (show 0 ≤ q^6*exp (q^2/4) by positivity)]

theorem source_point {q a b z : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (total : z ≤ a*q^3+b*q^2) (cap : z ≤ q^2/4) :
    z * exp z ≤ (a+b)*(q^6*exp (q^2/4)) := by
  have h : z ≤ (a+b)*q^6 := by
    rw [add_mul]
    exact total.trans (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by decide)) ha)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by decide)) hb))
  rw [← mul_assoc]
  exact mul_le_mul h (exp_le_exp.mpr cap) (exp_pos _).le (by positivity)

/-- A common sufficient smallness threshold for both rows. -/
theorem enough (dim : Module.finrank ℝ E = 3) {R C : ℝ}
    (hr : 0 < R) (hc : 0 ≤ C) (small : C ≤ 1/524288) (f : E → ℝ)
    (nonneg : ∀ x, 0 ≤ f x)
    (dom : ∀ x ∈ closedBall (0 : E) R, f x ≤ C * envelope ‖x‖) :
    (∫ x in closedBall (0 : E) R, f x * g x ∂μ) /
      (∫ x in closedBall (0 : E) R, g x ∂μ) ≤ 1/16 :=
  (average μ dim hr hc f nonneg dom).trans (by linarith)

end
end YMCS.Triple
