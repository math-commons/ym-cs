import GibbsDilation
import GibbsWindow
import Conditioned
import Mathlib.Analysis.InnerProductSpace.Basic
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {R : ℝ}

open Conditioned

lemma single (μ : Measure E) [μ.IsAddHaarMeasure] (R : ℝ) :
    Window (law μ R) (closedBall (0:E) R) := by
  letI := FiniteDimensional.proper ℝ E
  refine ⟨isCompact_closedBall _ _,?_⟩
  apply Measure.ae_smul_measure _ _
  exact (ae_restrict_mem measurableSet_closedBall).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma mode_bound {f : E → ℝ} {x m : E}
    (q : f x + f m - 2*f (mid m x) ≤ dist x m ^ 2 / 8)
    (h : f x - ‖x‖^2/2 ≤ f m - ‖m‖^2/2) :
    dist x m ^ 2 * exp (f x - ‖x‖^2/2) ≤
      16 * exp (f (mid m x) - ‖mid m x‖^2/2) := by
  have b : dist x m ^ 2 / 16 ≤ f (mid m x) - ‖mid m x‖^2/2 - (f x - ‖x‖^2/2) := by
    rw [mid,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹), dist_eq_norm]
    rw [dist_eq_norm,mid] at q
    linarith only [q,h,parallelogram_law_with_norm ℝ x m]
  have a := b.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at a
  linarith only [a]

def Bent (R : ℝ) (f : E → ℝ) : Prop := ∀ x ∈ closedBall (0:E) R,
  ∀ y ∈ closedBall (0:E) R, f x + f y - 2*f (mid y x) ≤ dist x y ^ 2 / 8

/-- Uniform second moment around a maximizer of the full conditional
density, with no condition on the location of the maximizer. -/
theorem mode (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3)
    (r : 0 < R) {f : E → ℝ} (c : Continuous f) (q : Bent R f) :
    ∃ m ∈ closedBall (0:E) R, avg (law μ R) f (fun x => dist x m ^ 2) ≤ 128 := by
  letI := FiniteDimensional.proper ℝ E
  letI := prob μ r
  let v := fun x => f x - ‖x‖^2/2
  have vc : Continuous v := by unfold v; fun_prop
  obtain ⟨m,b,u⟩ := (isCompact_closedBall (0:E) R).exists_isMaxOn
    ⟨0,mem_closedBall_self r.le⟩ vc.continuousOn
  refine ⟨m,b,?_⟩
  rw [avg,div_le_iff₀ ((single μ R).pos c),part,eval,eval,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Triple.positive μ r).le
  simp only [Triple.g,mul_assoc,← Real.exp_add,neg_div,← sub_eq_add_neg]
  refine le_trans (b := ∫ x in closedBall (0:E) R, 16*exp (v (mid m x)) ∂μ) ?_ ?_
  · apply integral_mono_ae
    · apply ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
      exact (by fun_prop : Continuous _).continuousOn
    · apply ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
      unfold mid
      exact (by fun_prop : Continuous _).continuousOn
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x a
    exact mode_bound (q x a m b) (u a)
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left
      (dilate (μ := μ) dim _ vc.rexp (fun _ => (exp_pos _).le) b)
      (by norm_num : (0:ℝ) ≤ 16)).trans_eq (by unfold v; ring)

end YMCS.Gibbs
end
