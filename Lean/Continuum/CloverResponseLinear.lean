import TorusMarkSecant
import TorusMarkRetainedLocal
import Mathlib.MeasureTheory.Integral.Pi
/-! Linearity of the actual signed mean, without a positive-measure assumption. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}

lemma weighted (b : Continuous f) (β : ℝ) (k : ℤ) :
    Integrable (fun U => density β k U * f U) (prior N) :=
  ((density_continuous _ _).mul b).integrable_of_hasCompactSupport (.of_compactSpace _)

lemma avg_const (z : Z N β k ≠ 0) (c : ℂ) :
    expectation β k (fun _ : Field N => c) = c := by
  rw [expectation,integral_mul_const]
  exact mul_div_cancel_left₀ _ z

lemma avg_sub (b : Continuous f) (d : Continuous h) (β : ℝ) (k : ℤ) :
    expectation β k (fun U => f U - h U) = expectation β k f - expectation β k h := by
  simp only [expectation,mul_sub]
  rw [integral_sub (weighted b _ _) (weighted d _ _),sub_div]

lemma avg_left (β : ℝ) (k : ℤ) (c : ℂ) (f : Field N → ℂ) :
    expectation β k (fun U => c * f U) = c * expectation β k f := by
  simp only [expectation,mul_left_comm (density β k _) c]
  rw [integral_const_mul,mul_div_assoc]

lemma avg_right (β : ℝ) (k : ℤ) (f : Field N → ℂ) (c : ℂ) :
    expectation β k (fun U => f U * c) = expectation β k f * c := by
  simp only [expectation,← mul_assoc]
  rw [integral_mul_const,mul_div_right_comm]

lemma avg_div (β : ℝ) (k : ℤ) (f : Field N → ℂ) (c : ℂ) :
    expectation β k (fun U => f U / c) = expectation β k f / c := by
  simp only [div_eq_mul_inv,avg_right]

end YMCS.Marked.Replicas
end
