import ParityWickQuadratic
import Mathlib.Analysis.InnerProductSpace.Calculus
/-!
# Connected contraction with one or two quadratic legs

The disconnected traces cancel at the first differentiation. A
second quadratic leg then gives a trace of a product, even if the
other matrix is not symmetric.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Curvature.Block.Matching.Wick
variable {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
open Jet.Response
variable (A B : E →L[ℝ] E)

theorem cov_shift {f : E → ℝ} (a : Poly f) :
    cov (stdGaussian E) (Q A) f = ∫ z, shift A f z ∂stdGaussian E := by
  rw [cov,quadratic_stein A a,mean]
  ring

theorem third_shift {f g : E → ℝ} (a : Poly f) (b : Poly g) :
    third (stdGaussian E) (Q A) f g =
      cov (stdGaussian E) f (shift A g) + cov (stdGaussian E) g (shift A f) := by
  rw [third,cov_shift A (a.mul b),cov_shift A b,cov_shift A a]
  have d : shift A (fun z => f z * g z) =
      fun z => f z * shift A g z + g z * shift A f z := by
    funext z
    simp only [shift,fderiv_fun_mul (a.diff _) (b.diff _),_root_.add_apply,_root_.smul_apply,
      smul_eq_mul]
  rw [d,integral_add ((a.mul (shift_poly A b)).integrable _)
    ((b.mul (shift_poly A a)).integrable _),cov,cov]
  ring

section
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

lemma shift_Q (a : A.toLinearMap.IsSymmetric) (z : E) :
    shift A (Q B) z = Q (B.comp A) z + Q (A.comp B) z := by
  have d := fderiv_inner_apply ℝ (f:=@id E) (g:=B) (x:=z)
    differentiableAt_id B.differentiableAt (A z)
  rw [B.hasFDerivAt.fderiv,fderiv_id] at d
  exact d.trans (congrArg (_ + ·) (a z (B z)))

lemma shift_symm (a : A.toLinearMap.IsSymmetric) (b : B.toLinearMap.IsSymmetric) :
    shift A (Q B) = fun z => 2 * Q (A.comp B) z := by
  funext z
  have k : Q (B.comp A) z = Q (A.comp B) z :=
    (b z (A z)).symm.trans ((real_inner_comm _ _).trans (a z (B z)))
  rw [shift_Q A B a,k,two_mul]

end

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma tr_cycle : tr (B.comp A) = tr (A.comp B) :=
  LinearMap.trace_mul_comm ℝ B.toLinearMap A.toLinearMap

theorem cov_Q (a : A.toLinearMap.IsSymmetric) :
    cov (stdGaussian E) (Q A) (Q B) = 2 * tr (A.comp B) := by
  rw [cov_shift A (Q_poly B),funext (shift_Q A B a),
    integral_add ((Q_poly _).integrable _) ((Q_poly _).integrable _),mean,mean,
    tr_cycle A B,two_mul]

#print axioms cov_shift
#print axioms third_shift
#print axioms shift_symm
#print axioms cov_Q
end YMCS.Curvature.Block.Matching.Wick
end
