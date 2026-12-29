import BulkNormal
/-!
# The free normal moments and logarithm in one eigenbasis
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

open LatticePaths

namespace BulkFree

lemma herm (N : Shape) : IsHermitian (remainder N) :=
  (isHermitian_one).sub (isHermitian_conjTranspose_mul_self _)

def evs (N : Shape) := (herm N).eigenvalues
def diagValues (N : Shape) := Matrix.diagonal (fun i => ((evs N i):ℂ))
def changeFrame (N : Shape) : unitary (Kernel N) := (herm N).eigenvectorUnitary

lemma diagonalize (N : Shape) :
    remainder N = Unitary.conjStarAlgAut ℂ (Kernel N) (changeFrame N) (diagValues N) :=
  (herm N).spectral_theorem

lemma eig_bound (j : State N) : |evs N j| ≤ 49/50 := by
  have h := strict N
  erw [diagonalize,Unitary.conjStarAlgAut_apply,CStarRing.norm_mul_coe_unitary _
    (star (changeFrame N)),CStarRing.norm_coe_unitary_mul,diagValues,l2_opNorm_diagonal] at h
  simpa using (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 49/50)).mp h j

lemma pow_trace (N : Shape) (k : ℕ) :
    (remainder N ^ k).trace.re = ∑ i, (evs N i)^k := by
  rw [diagonalize,← map_pow,Unitary.conjStarAlgAut_apply,trace_mul_cycle,
    (changeFrame N).property.1,Matrix.one_mul,diagValues,diagonal_pow,trace_diagonal,
    Complex.re_sum]
  simp only [Pi.pow_apply,← Complex.ofReal_pow,Complex.ofReal_re]

lemma comp_det (N : Shape) :
    ‖(1 - remainder N).det‖ = ∏ j, (1 - evs N j) := by
  have s : 1 - remainder N = Unitary.conjStarAlgAut ℂ (Kernel N) (changeFrame N)
      (1 - diagValues N) := by rw [map_sub,map_one,← diagonalize]
  rw [s,Unitary.conjStarAlgAut_apply,det_mul,det_mul,mul_right_comm,← det_mul,
    (changeFrame N).property.2,det_one,one_mul,diagValues,
    ← diagonal_one,diagonal_sub,det_diagonal,norm_prod]
  refine prod_congr rfl fun j _ => ?_
  have h : 0 ≤ 1 - evs N j := by linarith [(abs_le.mp (eig_bound j)).2]
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg h]

end BulkFree

end LocalDet

#print axioms LocalDet.BulkFree.herm
#print axioms LocalDet.BulkFree.diagonalize
#print axioms LocalDet.BulkFree.eig_bound
#print axioms LocalDet.BulkFree.pow_trace
#print axioms LocalDet.BulkFree.comp_det

end FiveBox
end YMCS.Marked.FiniteLevel
