import Triple
import Mathlib.MeasureTheory.Group.Integral
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {R : ℝ}

def mid (m x : E) := (2 : ℝ)⁻¹ • (x + m)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma mid_mem {x m : E} (a : x ∈ closedBall (0:E) R) (b : m ∈ closedBall (0:E) R) :
    mid m x ∈ closedBall (0:E) R := by
  simp only [mem_closedBall,dist_zero_right] at a b ⊢
  rw [mid,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  linarith [norm_add_le x m]

/-- A midpoint change of variables keeps the cutoff, including for modes
on its boundary. No regularity of a boundary chart is needed. -/
theorem dilate (dim : Module.finrank ℝ E = 3) (f : E → ℝ)
    (c : Continuous f) (p : ∀ x, 0 ≤ f x)
    {m : E} (b : m ∈ closedBall (0:E) R) :
    (∫ x in closedBall (0:E) R, f (mid m x) ∂μ) ≤
      8 * ∫ x in closedBall (0:E) R, f x ∂μ := by
  letI := FiniteDimensional.proper ℝ E
  let B := closedBall (0:E) R
  let F := B.indicator f
  have e : (∫ x, F (mid m x) ∂μ) = 8 * ∫ x in B, f x ∂μ := by
    change (∫ x, (fun y => F ((2:ℝ)⁻¹ • y)) (x+m) ∂μ) = _
    rw [integral_add_right_eq_self (fun y => F ((2:ℝ)⁻¹ • y)) m,Measure.integral_comp_inv_smul_of_nonneg μ F
      (by norm_num : (0:ℝ) ≤ 2),dim]
    unfold F B
    rw [integral_indicator measurableSet_closedBall,smul_eq_mul]
    norm_num
  have nn (x) : 0 ≤ F (mid m x) :=
    Set.indicator_nonneg (fun y _ => p y) _
  have it : Integrable (fun x => F (mid m x)) μ := by
    have t : Integrable F μ := (integrable_indicator_iff measurableSet_closedBall).mpr
      (c.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    exact (t.comp_smul (by norm_num : (2:ℝ)⁻¹ ≠ 0)).comp_add_right m
  rw [← e]
  refine le_trans (b := ∫ x in B, F (mid m x) ∂μ) (le_of_eq ?_)
    (setIntegral_le_integral it (Eventually.of_forall nn))
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with x h
  exact (Set.indicator_of_mem (mid_mem h b) _).symm

end YMCS.Gibbs
end
