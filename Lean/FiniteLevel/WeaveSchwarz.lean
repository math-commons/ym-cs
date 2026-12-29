import PulseMixture
import ScreenDrift
/-!
# Cut a cyclic matrix word through a contractive insertion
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

namespace Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.L2Operator
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]
variable [DecidableEq I] {A B C V : Mat I} {i j m n : ℕ}


omit [DecidableEq I] in
lemma column (X : Mat I) : (trace (Xᴴ*X)).re = ∑ i, ∑ j, ‖X j i‖^2 := by
  simp only [trace,diag_apply,mul_apply,conjTranspose_apply,Complex.re_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re,Complex.sq_norm,Complex.normSq_apply]

omit [DecidableEq I] in
lemma schwarz (X Y : Mat I) :
    2*‖trace (X*Y)‖ ≤ (trace (Xᴴ*X)).re + (trace (Yᴴ*Y)).re := by
  rw [column,column,trace,Finset.sum_comm (f:=fun i j => ‖X j i‖^2),
    ← sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [diag_apply,mul_apply,← sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [norm_mul]
  nlinarith only [sq_nonneg (‖X i j‖ - ‖Y j i‖)]

lemma attenuate (v : ‖V‖ ≤ 1) (X : Mat I) :
    (trace ((V*X)ᴴ*(V*X))).re ≤ (trace (Xᴴ*X)).re := by
  rw [column,column]
  refine sum_le_sum fun i _ => ?_
  let u := (EuclideanSpace.equiv I ℂ).symm (fun j => X j i)
  have h := (l2_opNorm_mulVec V u).trans (mul_le_of_le_one_left (norm_nonneg _) v)
  have w := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at w
  exact w

theorem cut (v : ‖V‖ ≤ 1) (X Y : Mat I) :
    2*‖trace (V*(X*Y))‖ ≤ ‖trace (Xᴴ*X)‖ + ‖trace (Yᴴ*Y)‖ := by
  rw [← Matrix.mul_assoc]
  exact (schwarz _ _).trans (add_le_add ((attenuate v X).trans (Complex.re_le_norm _))
    (Complex.re_le_norm _))

#print axioms schwarz
#print axioms attenuate
#print axioms cut

end Interlace
end YMCS.Torus.WilsonLoop.Time
