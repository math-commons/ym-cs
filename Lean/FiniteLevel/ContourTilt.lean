import ContourSchwarz
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
/-!
# The fixed real comparison has only a quadratic phase cost
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Contour

open MeasureTheory Metric Complex
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (w φ : X → ℝ)

def tilt (z : ℂ) : ℂ := ∫ x, (w x : ℂ) * Complex.exp (z * (φ x : ℂ)) ∂μ

lemma symmetry : tilt μ w φ (-I) = conj (tilt μ w φ I) := by
  rw [tilt,tilt,← integral_conj]
  simp [← Complex.exp_conj]

lemma axis (F : ℂ → ℂ) (a c : ℝ) (z : ℂ)
    (h : tilt μ w φ z = Complex.exp (a + z*c + F z)) (hz : z.re = 0) :
    ‖tilt μ w φ z‖ = Real.exp (a + (F z).re) := by
  rw [h,norm_exp]
  simp [hz]

theorem phase_loss {R B : ℝ} {F : ℂ → ℂ} (a c : ℝ) (hR : 1 < R)
    (h : DifferentiableOn ℂ F (ball 0 R))
    (b : ∀ z ∈ ball (0:ℂ) R, ‖F z‖ ≤ B)
    (evaluate : ∀ z ∈ ball (0:ℂ) R, tilt μ w φ z = Complex.exp (a + z*c + F z)) :
    (∫ x, w x ∂μ) ≤ ‖tilt μ w φ I‖ * Real.exp (2*B*(1/R)^2) := by
  have m := axis μ w φ F a c (-I) (evaluate _ (by simpa [mem_ball] using hR)) (by simp)
  have p := axis μ w φ F a c I (evaluate _ (by simpa [mem_ball] using hR)) (by simp)
  have o := axis μ w φ F a c 0 (evaluate _ (mem_ball_self (by linarith))) (by simp)
  rw [symmetry, RCLike.norm_conj, p] at m
  have eq := Real.exp_injective m
  have hx : (F (-I)).re = (F I).re := by linarith only [eq]
  have n : tilt μ w φ 0 = Complex.ofReal (∫ x, w x ∂μ) := by simp [tilt,integral_complex_ofReal]
  have le : (∫ x, w x ∂μ) ≤ ‖tilt μ w φ 0‖ := by
    rw [n,Complex.norm_real,Real.norm_eq_abs]
    exact le_abs_self _
  refine le.trans ?_
  rw [o,p,← Real.exp_add,Real.exp_le_exp]
  linarith only [price hR h b hx]

#print axioms symmetry
#print axioms phase_loss

end YMCS.Contour
