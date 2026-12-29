import ColumnOrthogonal
import ColumnDecay
/-!
# Exact free reference determinant and lower bound on column lengths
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

def weight (A : Kernel N) (j : State N) := ∑ i, ‖A i j‖^2

lemma gram_entry (A : Kernel N) (j : State N) :
    (Aᴴ*A) j j = (weight A j : ℂ) := by
  simp only [weight,Complex.ofReal_sum,Complex.ofReal_pow,mul_apply,conjTranspose_apply,
    Complex.star_def,Complex.conj_mul']

lemma gram_det (A : Kernel N) :
    (Aᴴ*A).det = ((‖A.det‖^2 : ℝ) : ℂ) := by
  rw [det_mul,det_conjTranspose,Complex.star_def,Complex.conj_mul',Complex.ofReal_pow]

lemma gram_diag (N : Shape) : (base N)ᴴ * base N =
    Matrix.diagonal (fun j => (weight (base N) j : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst j
    rw [diagonal_apply_eq,gram_entry]
  · rw [diagonal_apply_ne _ h,orthogonal h]

theorem product (N : Shape) :
    ∏ j, weight (base N) j = ‖(dirac (1:Field N)).det‖^2 := by
  have h := gram_det (base N)
  rw [gram_diag,det_diagonal] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_prod,h,base,det_mul,basis_det,mul_one]

lemma expand_col (A : Kernel N) (j : State N) :
    ‖WithLp.toLp 2 (A.col j)‖^2 = weight A j := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

lemma action_col (A B : Kernel N) (j : State N) :
    act A (WithLp.toLp 2 (B.col j)) = WithLp.toLp 2 ((A*B).col j) := by
  rw [act,toEuclideanCLM_toLp]
  rfl

theorem at_least (j : State N) : 1 ≤ weight (base N) j := by
  have h := (singular (N:=N) (WithLp.toLp 2 ((basis N).col j))).1
  rw [action_col] at h
  rw [base,← expand_col]
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) h 2)
  rw [expand_col]
  have b := single_le_sum (f:=fun i => ‖basis N i j‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)
  rw [fixed (i:=j) (j:=j) le_rfl,one_apply_eq,norm_one,one_pow] at b
  exact b

end LocalDet

#print axioms LocalDet.gram_entry
#print axioms LocalDet.gram_det
#print axioms LocalDet.gram_diag
#print axioms LocalDet.product
#print axioms LocalDet.expand_col
#print axioms LocalDet.action_col
#print axioms LocalDet.at_least

end FiveBox
end YMCS.Marked.FiniteLevel
