import CloverResponseEnergy
import CloverResponseSigned
/-! The Wilson conditional expectation is an orthogonal projection onto exterior observables. -/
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

theorem schwarz (β : ℝ) (b : Continuous f) (c : Continuous h) :
    ‖expectation β 0 (fun U => f U * h U)‖^2 ≤ power β f * power β h := by
  rw [expectation,norm_div,div_pow,power,power,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right (sq_integral β b c) (sq_nonneg _)

lemma conj_power (β : ℝ) (f : Field N → ℂ) :
    power β (fun U => conj (f U)) = power β f := by
  simp only [power,square,RCLike.norm_conj]

theorem square_power (β : ℝ) (f : Field N → ℂ) :
    ‖expectation β 0 (fun U => f U * conj (f U))‖ = power β f := by
  have e : (∫ U, density β 0 U * (f U * conj (f U)) ∂prior N) = (square β f:ℂ) := by
    simp only [square,zero_density,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul,integral_complex_ofReal]
  rw [expectation,e,norm_div,Complex.norm_real,Real.norm_of_nonneg (square_nn β f)]
  rfl

theorem test_against (S : Set (Site N)) (β : ℝ) (b : Continuous f) (c : Continuous h)
    (q : Detached S h) :
    expectation β 0 (fun U => f U * h U) =
      expectation β 0 (fun U => relax S β f U * h U) := by
  apply sub_eq_zero.mp
  rw [swap_cost S β 0 b c q]
  simp [debit,defect_zero]

end YMCS.Marked.Replicas
end
