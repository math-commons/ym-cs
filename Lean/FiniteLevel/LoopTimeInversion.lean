import LoopTimeFourier
/-!
# The exact Fourier mixture of a one-sided exponential tail
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Ribbon
open MomentCap
variable {β r : ℝ} {k : ℤ}

open scoped FourierTransform
open Real
lemma fraction (x : ℝ) :
    (1:ℂ) / (1 - x*Complex.I) - 1 / (-1 - x*Complex.I) =
      (↑(2 * (1+x^2)⁻¹:ℝ):ℂ) := by
  have a : (1:ℂ) - x*Complex.I ≠ 0 := by
    intro h
    simpa using congrArg Complex.re h
  have b : (-1:ℂ) - x*Complex.I ≠ 0 := by
    intro h
    simpa using congrArg Complex.re h
  rw [div_sub_div _ _ a b,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_inv]
  rw [show ((1:ℂ)-x*Complex.I)*(-1-x*Complex.I) = - ↑(1+x^2:ℝ) by
        push_cast
        linear_combination (x:ℂ)^2 * Complex.I_sq]
  rw [div_eq_mul_inv,inv_neg]
  ring

lemma transform : 𝓕 laplace = fun w => (cauchy w:ℂ) :=
  funext fun w => (transform_aux w).trans (fraction (2*π*w))

theorem cauchy_mixture (x : ℝ) :
    ∫ w, (cauchy w:ℂ) * phase w x = (Real.exp (-|x|):ℂ) := by
  have h : Continuous laplace := by unfold laplace; fun_prop
  have a : Integrable (𝓕 laplace) := by rw [transform]; exact cauchy_integrable.ofReal
  have e := congrFun (h.fourierInv_fourier_eq laplace_integrable a) x
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul,transform] at e
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun w => ?_)) e
  dsimp only
  rw [smul_eq_mul,mul_comm,phase,show -2*π*w*(-x) = 2*π*w*x by ring]

def soft (x : ℝ) := Real.exp (x - |x|)

lemma soft_one {x : ℝ} (h : 0 ≤ x) : soft x = 1 := by
  rw [soft,abs_of_nonneg h,sub_self,Real.exp_zero]

lemma soft_mixture (x : ℝ) :
    ∫ w, (cauchy w:ℂ) * ((Real.exp x:ℂ) * phase w x) = (soft x:ℂ) := by
  simp_rw [mul_left_comm (cauchy _:ℂ) (Real.exp x:ℂ),integral_const_mul,cauchy_mixture,
    ← Complex.ofReal_mul,← Real.exp_add,← sub_eq_add_neg,soft]

end Ribbon

#print axioms Ribbon.fraction
#print axioms Ribbon.transform
#print axioms Ribbon.cauchy_mixture
#print axioms Ribbon.soft_one
#print axioms Ribbon.soft_mixture

end YMCS.Torus.WilsonLoop.Time
