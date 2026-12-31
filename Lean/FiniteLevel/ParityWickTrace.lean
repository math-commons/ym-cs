import ParityWickConnected
/-!
# Third cumulant of three symmetric Gaussian quadratic forms

The covariance convention is bilinear. Each form uses the coefficient
of the square, so a Hessian must be divided by two before this theorem.
The result uses the ordinary finite-dimensional operator trace.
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
variable (A B C : E →L[ℝ] E)

lemma cov_twice (a : A.toLinearMap.IsSymmetric) :
    cov (stdGaussian E) (Q A) (fun z => 2 * Q B z) = 4 * tr (A.comp B) := by
  have e : cov (stdGaussian E) (Q A) (fun z => 2 * Q B z) =
      2 * cov (stdGaussian E) (Q A) (Q B) := by
    simp only [cov,mul_left_comm (Q A _) 2,integral_const_mul]
    ring
  rw [e,cov_Q A B a]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem tr_reverse (a : A.toLinearMap.IsSymmetric) (b : B.toLinearMap.IsSymmetric)
    (c : C.toLinearMap.IsSymmetric) :
    tr (B.comp (A.comp C)) = tr (C.comp (A.comp B)) := by
  let u := stdOrthonormalBasis ℝ E
  rw [tr_sum _ u,tr_sum _ u]
  apply sum_congr rfl
  intro i _
  let x := u i
  change ⟪x,B (A (C x))⟫ = ⟪x,C (A (B x))⟫
  exact (b x _).symm.trans ((a (B x) (C x)).symm.trans
    ((real_inner_comm _ _).trans (c x _)))

theorem third_trace (a : A.toLinearMap.IsSymmetric) (b : B.toLinearMap.IsSymmetric)
    (c : C.toLinearMap.IsSymmetric) :
    third (stdGaussian E) (Q A) (Q B) (Q C) = 8 * tr (A.comp (B.comp C)) := by
  rw [third_shift A (Q_poly B) (Q_poly C),shift_symm A B a b,shift_symm A C a c,
    cov_twice B _ b,cov_twice C _ c,tr_reverse A B C a b c,tr_cycle (A.comp B) C]
  change 4 * tr (A.comp (B.comp C)) + 4 * tr (A.comp (B.comp C)) = _
  ring

#print axioms tr_reverse
#print axioms third_trace
end YMCS.Curvature.Block.Matching.Wick
end
