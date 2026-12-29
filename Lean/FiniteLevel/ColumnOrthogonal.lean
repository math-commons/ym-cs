import ColumnSeries
/-!
# Orthogonality of the free Wilson images
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace LocalDet
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
open WilsonFree
variable {N : Shape}

lemma normal_zero {i j : State N} (h : key i < key j) :
    ((free N)ᴴ * free N * basis N) i j = 0 := by
  have s := series_eq i j
  rw [pick,if_pos h,one_mul,remainder,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply,
    one_apply_ne (show i ≠ j by rintro rfl; exact lt_irrefl _ h),sub_zero] at s
  exact (sub_eq_self.mp s.symm)

lemma gram_zero {i j : State N} (h : key i < key j) :
    ((free N * basis N)ᴴ * (free N * basis N)) i j = 0 := by
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (free N)ᴴ,mul_apply]
  refine sum_eq_zero fun a _ => ?_
  by_cases p : key a ≤ key i
  · rw [normal_zero (p.trans_lt h),mul_zero]
  · have e : a ≠ i := by rintro rfl; exact p le_rfl
    rw [conjTranspose_apply,fixed (not_le.mp p).le,one_apply_ne e,star_zero,zero_mul]

def base (N : Shape) := dirac (1 : Field N) * basis N

lemma upper_zero {i j : State N} (h : key i < key j) :
    ((base N)ᴴ * base N) i j = 0 := by
  have e := gram_zero h
  rw [free,Matrix.smul_mul,conjTranspose_smul,star_trivial,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_apply,Matrix.smul_apply] at e
  exact (smul_eq_zero.mp ((smul_eq_zero.mp e).resolve_left (by norm_num))).resolve_left
    (by norm_num)

theorem orthogonal {i j : State N} (h : i ≠ j) :
    ((base N)ᴴ * base N) i j = 0 := by
  rcases lt_or_gt_of_ne (key_inj.ne h) with u | u
  · exact upper_zero u
  · rw [← (isHermitian_conjTranspose_mul_self (base N)).apply i j,upper_zero u,star_zero]

end LocalDet

#print axioms LocalDet.normal_zero
#print axioms LocalDet.gram_zero
#print axioms LocalDet.upper_zero
#print axioms LocalDet.orthogonal

end FiveBox
end YMCS.Marked.FiniteLevel
