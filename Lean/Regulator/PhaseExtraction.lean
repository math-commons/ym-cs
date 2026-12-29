import PhaseWheel

set_option autoImplicit false
open Finset MeasureTheory
open scoped Classical
namespace YMCS.PeriodicCoefficient
noncomputable section
open AbsoluteComposition AbsoluteSeries Occurrence Evaluation
variable {α : Type} [Fintype α] {r B : ℝ}

attribute [local instance] circleMeas circleBorel

def mode (X : Series α) (m : α →₀ ℕ) (r : ℝ) (n : α →₀ ℕ) (g : α → Circle) :=
  power (wheel r g) n * entry n X / phase m g

lemma mode_integrable (X : Series α) (m n : α →₀ ℕ) (r : ℝ) :
    Integrable (mode X m r n) (uniform α) := by
  apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
  unfold mode
  simp_rw [wheel_eval]
  exact ((continuous_const.mul (phase_cont n)).mul continuous_const).div
    (phase_cont m) (phase_ne m)

omit [Fintype α] in
lemma radial_test (h : 0 ≤ r) (e : r ≤ 1) (g : α → Circle) :
    ∀ i, ‖wheel r g i‖ ≤ 1 := fun i => (wheel_size h g i).trans_le e

lemma integral_mode (X : Series α) (m : α →₀ ℕ) (h : 0 ≤ r) (e : r ≤ 1) :
    Summable fun n => ∫ g, ‖mode X m r n g‖ ∂uniform α := by
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    (absolute X).1
  intro n
  have d := norm_integral_le_of_norm_le_const (μ := uniform α)
    (f := fun g => ‖mode X m r n g‖) (C := ‖entry n X‖)
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  refine (d (Filter.Eventually.of_forall (fun g => ?_))).trans_eq (by simp)
  rw [Real.norm_of_nonneg (norm_nonneg _),mode,norm_div,unit_phase,div_one]
  exact bounded (character _ (radial_test h e g)) _ _

lemma select_mode (X : Series α) (m : α →₀ ℕ) (r : ℝ) :
    (∑' n, ∫ g, mode X m r n g ∂uniform α) =
      (r:ℂ)^(slots m).card * entry m X := by
  rw [tsum_eq_single m]
  · have w (g : α → Circle) :
        mode X m r m g = (r:ℂ)^(slots m).card * entry m X := by
      rw [mode,wheel_eval,mul_right_comm,mul_div_cancel_right₀ _ (phase_ne _ _)]
    simp_rw [w]
    simp
  intro n h
  have w (g : α → Circle) : mode X m r n g =
      ((r:ℂ)^(slots n).card * entry n X) * (phase n g / phase m g) := by
    rw [mode,wheel_eval,mul_right_comm,mul_div_assoc]
  simp_rw [w]
  rw [integral_const_mul,off_diagonal h,mul_zero]

end
end YMCS.PeriodicCoefficient
