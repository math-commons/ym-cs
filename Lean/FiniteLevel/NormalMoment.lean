import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
/-!
# Exact monomial integration by parts for a complex normal mode
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Normal

open MeasureTheory
open scoped ComplexConjugate
variable {c : ℂ}


def kernel (c : ℂ) (x : ℝ) := Complex.exp (-c*(x:ℂ)^2)
def moment (c : ℂ) (m : ℕ) := ∫ x : ℝ, (x:ℂ)^m * kernel c x
def mass (c : ℂ) := moment c 0

lemma mass_sq (h : 0 < c.re) : mass c ^ 2 = Real.pi / c := by
  simpa [mass,moment,kernel] using integral_gaussian_sq_complex h

lemma mass_ne (h : 0 < c.re) : mass c ≠ 0 := by
  have hc : c ≠ 0 := by intro v; simp [v] at h
  have := mass_sq h
  intro z
  rw [z] at this
  exact (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hc)
    (by simpa using this.symm)

lemma gauss_int (h : 0 < c.re) (m : ℕ) :
    Integrable (fun x : ℝ => (x:ℂ)^m * kernel c x) := by
  have hn := (integrable_rpow_mul_exp_neg_mul_sq h
    (s := m) (by linarith [Nat.cast_nonneg (α := ℝ) m])).norm
  refine (integrable_norm_iff (by unfold kernel; fun_prop :
    AEStronglyMeasurable (fun x : ℝ => (x:ℂ)^m * kernel c x) volume)).mp ?_
  simp only [norm_mul,norm_pow,kernel,norm_cexp_neg_mul_sq,Complex.norm_real]
  simpa only [Real.rpow_natCast,norm_mul,norm_pow,
    Real.norm_of_nonneg (Real.exp_pos _).le] using hn

lemma power_deriv (m : ℕ) (x : ℝ) :
    HasDerivAt (fun u : ℝ => (u:ℂ)^(m+1)) (((m:ℂ)+1)*(x:ℂ)^m) x := by
  simpa using! (Complex.ofRealCLM.hasDerivAt (x := x)).pow (m+1)

lemma kernel_deriv (c : ℂ) (x : ℝ) :
    HasDerivAt (kernel c) ((-2*c)*x*kernel c x) x := by
  have h := (((Complex.ofRealCLM.hasDerivAt (x := x)).pow 2).const_mul (-c)).cexp
  convert h using 1
  · rfl
  · simp [kernel]
    ring

#print axioms mass_sq
#print axioms mass_ne
#print axioms gauss_int
#print axioms power_deriv
#print axioms kernel_deriv

end YMCS.Normal
