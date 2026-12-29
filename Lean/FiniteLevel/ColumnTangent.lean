import ColumnLengths
/-!
# A tangent inequality for complex Gram determinants, including the singular case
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

open scoped ComplexOrder

theorem tangent (A : Kernel N) :
    ‖A.det‖^2 ≤ exp (∑ j, (weight A j - 1)) := by
  let p := posSemidef_conjTranspose_mul_self A
  let v := p.isHermitian.eigenvalues
  have prod_v : ‖A.det‖^2 = ∏ i, v i := by
    apply Complex.ofReal_injective
    rw [← gram_det,Complex.ofReal_prod,p.isHermitian.det_eq_prod_eigenvalues]
    rfl
  have sum_v : ∑ j, weight A j = ∑ j, v j := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_sum]
    simp_rw [← gram_entry]
    exact p.isHermitian.trace_eq_sum_eigenvalues
  rw [prod_v,sum_sub_distrib,sum_v,← sum_sub_distrib,Real.exp_sum]
  exact prod_le_prod (fun i _ => p.eigenvalues_nonneg i)
    (fun i _ => (show v i ≤ _ by simpa using Real.add_one_le_exp (v i - 1)))

def scale (N : Shape) (j : State N) : ℂ := ↑(√(weight (base N) j))⁻¹

lemma scale_sq (j : State N) : ‖scale N j‖^2 = (weight (base N) j)⁻¹ := by
  rw [scale,Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt
    (zero_le_one.trans (at_least j))]

lemma scaled_weight (A : Kernel N) (j : State N) :
    weight (A * Matrix.diagonal (scale N)) j = weight A j / weight (base N) j := by
  simp only [weight,mul_diagonal,norm_mul,mul_pow,scale_sq,← sum_mul,div_eq_mul_inv]

lemma scaled_det (A : Kernel N) :
    ‖(A * Matrix.diagonal (scale N)).det‖^2 =
      ‖A.det‖^2 / ‖(dirac (1:Field N)).det‖^2 := by
  rw [det_mul,norm_mul,mul_pow,det_diagonal,norm_prod,← prod_pow]
  simp_rw [scale_sq]
  rw [prod_inv_distrib,product,div_eq_mul_inv]

def loss (A : Kernel N) (j : State N) :=
  (weight A j - weight (base N) j) / weight (base N) j

theorem relative (A : Kernel N) :
    ‖A.det‖^2 / ‖(dirac (1:Field N)).det‖^2 ≤ exp (∑ j, loss A j) := by
  have h := tangent (A * Matrix.diagonal (scale N))
  rw [scaled_det] at h
  refine h.trans (Real.exp_le_exp.mpr (sum_le_sum ?_))
  intro j _
  rw [scaled_weight,loss,sub_div,div_self (ne_of_gt (zero_lt_one.trans_le (at_least j)))]

end LocalDet

#print axioms LocalDet.tangent
#print axioms LocalDet.scale_sq
#print axioms LocalDet.scaled_weight
#print axioms LocalDet.scaled_det
#print axioms LocalDet.relative

end FiveBox
end YMCS.Marked.FiniteLevel
