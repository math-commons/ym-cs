import CellResponse

/-!
# The actual Schur kernel annihilates constant and exact link fields
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.Stokes
open Torus Torus.Cells TreeQuotient Finset
open scoped Classical
variable {X : Type} [AddCommGroup X] {M : Shape} {l : ℕ+}
open Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData
open AnalyticHistory AnalyticHistory.Powers
variable {β τ : ℝ} {F : Torus.Field (fine l M) → ℝ}
    {C : Schur.Cov (fine l M)}

open Schur.Window
variable (D : Schur.Cov M)


lemma longitudinal (q : Mode M) (j : Axis) :
    ∑ h, mat D q j h * diffSymbol q h = 0 := by
  rw [mat_apply]
  apply sum_eq_zero
  intro b _
  simp [FourierMinimum.wedge,Schur.k,mul_comm]

lemma mean_zero (j h : Axis) : ∑ z, (kernel D z j h).re = 0 := by
  have e (q : Mode M) : ∑ z, q (-z) = ∑ z, q z :=
    Equiv.sum_comp (Equiv.neg _) q
  have t : ∑ z, kernel D z j h = 0 := by
    simp only [Schur.Window.kernel,rowCoef,← sum_div]
    rw [sum_comm]
    apply div_eq_zero_iff.mpr
    left
    refine sum_eq_zero (fun q _ => ?_)
    rw [← sum_mul,e,AddChar.sum_eq_ite]
    by_cases a : q = 0
    · simp [a,mat,Schur.zero_k]
    simp [a]
  rw [← Complex.re_sum,t,Complex.zero_re]

lemma gradient_complex (j : Axis) (f : Site M → ℂ) :
    ∑ h, ∑ z, kernel D z j h * (f (z + Prediction.d M h) - f z) = 0 := by
  have e (q : Mode M) (h : Axis) :
      ∑ z, q (-z) * mat D q j h * (f (z + Prediction.d M h) - f z) =
      mat D q j h * diffSymbol q h * ∑ z, q (-z) * f z := by
    simp only [mul_assoc,mul_left_comm (q (-_)) (mat D q j h),← mul_sum]
    simp only [mul_sub,sum_sub_distrib,diffSymbol]
    rw [Cells.translated f q (Prediction.d M h)]
    ring
  simp only [Schur.Window.kernel,rowCoef,div_mul_eq_mul_div,sum_mul,← sum_div]
  have g (h : Axis) : ∑ z, ∑ q : Mode M, q (-z) * mat D q j h *
          (f (z + Prediction.d M h) - f z) =
      ∑ q : Mode M, mat D q j h * diffSymbol q h * ∑ z, q (-z) * f z := by
    rw [sum_comm]
    exact sum_congr rfl fun q _ => e q h
  simp only [g]
  rw [sum_comm]
  simp only [← sum_mul,longitudinal,zero_mul,sum_const_zero,zero_div]

theorem gradient_zero (j : Axis) (f : Site M → ℝ) :
    ∑ h, ∑ z, (kernel D z j h).re * (f (z + Prediction.d M h) - f z) = 0 := by
  have t := congrArg Complex.re (gradient_complex D j (fun z => (f z : ℂ)))
  simpa only [Complex.re_sum,← Complex.ofReal_sub,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.zero_re] using t

#print axioms longitudinal
#print axioms mean_zero
#print axioms gradient_complex
#print axioms gradient_zero

end YMCS.Descent.Stokes
