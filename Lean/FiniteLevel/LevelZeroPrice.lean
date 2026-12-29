import LevelZeroAnalytic
/-!
# Exponential cost of a real centered phase on the fixed support
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
namespace ZeroFree
open Metric
variable {R B D a c : ℝ} {F T : ℂ → ℂ} {z w : ℂ}
open ProbabilityTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {g φ : X → ℝ}
def moment (g φ : X → ℝ) (R : ℝ) (x : X) := g x * exp (R*|φ x|)

lemma tilt_upper (nn : ∀ x, 0 ≤ g x) (he : Integrable (moment g φ R) μ)
    (hz : z ∈ ball (0:ℂ) R) :
    ‖Contour.tilt μ g φ z‖ ≤ ∫ x, moment g φ R x ∂μ := by
  refine norm_integral_le_of_norm_le he (ae_of_all _ fun x => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nn x),
    Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (nn x)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm z).trans
    (by simpa only [dist_zero_right] using (mem_ball.mp hz).le)) (abs_nonneg _)

lemma tilt_origin (nn : ∀ x, 0 ≤ g x) (h : Contour.tilt μ g φ 0 ≠ 0) :
    0 < ∫ x, g x ∂μ ∧ Contour.tilt μ g φ 0 = Complex.exp (Real.log (∫ x, g x ∂μ)) := by
  have z : Contour.tilt μ g φ 0 = Complex.ofReal (∫ x, g x ∂μ) := by
    simp [Contour.tilt,integral_complex_ofReal]
  have p : 0 < ∫ x, g x ∂μ := (integral_nonneg nn).lt_of_ne fun e =>
    h (by rw [z,← e,Complex.ofReal_zero])
  exact ⟨p,by rw [z,← Complex.ofReal_exp,Real.exp_log p]⟩

#print axioms tilt_upper
#print axioms tilt_origin

end ZeroFree

end YMCS.Level.PureGuard
