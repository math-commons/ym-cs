import CloverResponseResidual
/-! A quantitative all-level bound using the exterior approximation error of the signed determinant. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}

lemma deflate (β : ℝ) (k : ℤ) (b : Continuous f) (c : Continuous h) (e : Detached S h) :
    expectation β k (fluct S β f h) = debit S β k f h := by
  unfold fluct
  simp only [sub_mul]
  rw [avg_sub (f:=fun U => f U*h U) (h:=fun U => relax S β f U*h U)
    (b.mul c) ((relax_cont S β b).mul c),swap_cost S β k b c e]

lemma normalize (p : 0 ≤ β) (k : ℤ) (f : Field N → ℂ) :
    expectation β k f = (Z N β 0 / Z N β k) *
      expectation β 0 (fun U => determinant k U * f U) := by
  have a (U : Field N) :
      density β 0 U * (determinant k U * f U) = density β k U * f U := by
    rw [zero_density,← mul_assoc]
    rfl
  simp only [expectation,a]
  rw [div_mul_eq_mul_div,mul_div_cancel₀ _ (norm_pos_iff.mp (zpos p 0 N))]

theorem error_estimate (p : 0 ≤ β) (k : ℤ) (b : Continuous f) (c : Continuous h)
    (e : Detached S h) (a : Continuous D) (y : Detached S D) :
    ‖debit S β k f h‖^2 ≤
      (‖Z N β 0‖ / ‖Z N β k‖)^2 *
        (power β (fun U => determinant k U - D U) * power β (fluct S β f h)) := by
  rw [← deflate β k b c e,normalize p,← reduce_det β k b c e a y,norm_mul,norm_div,mul_pow]
  exact mul_le_mul_of_nonneg_left
    (schwarz β (f:=fun U => determinant k U - D U) ((determinant_continuous k).sub a)
      (fluct_cont S β b c)) (sq_nonneg _)

theorem local_estimate (p : 0 ≤ β) (k : ℤ) (b : Continuous f) (c : Continuous h)
    (e : Detached S h) :
    ‖debit S β k f h‖^2 ≤
      (‖Z N β 0‖ / ‖Z N β k‖)^2 *
        (power β (fun U => determinant k U - relax S β (determinant k) U) *
          power β (fluct S β f h)) :=
  error_estimate p k b c e (relax_cont S β (determinant_continuous k)) (relax_fixed _ _ _)

end YMCS.Marked.Replicas
end
