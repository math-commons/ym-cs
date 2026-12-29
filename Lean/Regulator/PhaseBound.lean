import PhaseExtraction

set_option autoImplicit false
open Finset MeasureTheory
open scoped Classical
namespace YMCS.PeriodicCoefficient
noncomputable section
open AbsoluteComposition AbsoluteSeries Occurrence Evaluation
variable {α : Type} [Fintype α] {r B : ℝ}

attribute [local instance] circleMeas circleBorel

theorem coefficient_bound (X : Series α) (h : 0 ≤ r) (e : r ≤ 1)
    (b : ∀ g : α → Circle,
       ‖test (character _ (radial_test h e g)) X‖ ≤ B) (m : α →₀ ℕ) :
    r^(slots m).card * ‖entry m X‖ ≤ B := by
  have i := integral_tsum_of_summable_integral_norm
    (fun n => mode_integrable X m n r) (integral_mode X m h e)
  rw [select_mode] at i
  have j : ‖(r:ℂ)^(slots m).card * entry m X‖ = r^(slots m).card * ‖entry m X‖ := by
    simp [norm_pow,abs_of_nonneg h]
  rw [← j,i]
  refine (norm_integral_le_of_norm_le_const (C := B)
    (Filter.Eventually.of_forall fun g => ?_)).trans_eq (by simp)
  simp only [mode,tsum_div_const,norm_div,unit_phase,div_one]
  exact b g

end
end YMCS.PeriodicCoefficient
