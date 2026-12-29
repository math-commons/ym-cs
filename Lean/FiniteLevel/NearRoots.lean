import NearProduct
/-!
# An entrywise perturbation bounds every characteristic root and the determinant
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

namespace Near
open Matrix LocalDet
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] {B : Matrix I I ℂ} {t : ℝ}

lemma root_error (h : ∀ i j, ‖(B-1) i j‖ ≤ t) {z : ℂ} (e : z ∈ B.charpoly.roots) :
    ‖z-1‖ ≤ Fintype.card I * t := by
  have a : Module.End.HasEigenvalue B.toLin' z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_toLin']
    exact (Polynomial.mem_roots (Matrix.charpoly_monic B).ne_zero).mp e
  obtain ⟨v,b,n⟩ := a.exists_hasEigenvector
  have u : B *ᵥ v = z • v := Module.End.mem_eigenspace_iff.mp b
  have d : (B-1) *ᵥ v = (z-1) • v := by
    rw [Matrix.sub_mulVec,u,one_mulVec,sub_smul,one_smul]
  obtain ⟨j,p⟩ := Function.ne_iff.mp n
  obtain ⟨i,_,m⟩ := univ.exists_max_image (fun k => ‖v k‖) ⟨j,mem_univ _⟩
  have q : 0 < ‖v i‖ := (norm_pos_iff.mpr (show v j ≠ 0 from p)).trans_le (m j (mem_univ _))
  apply le_of_mul_le_mul_right _ q
  rw [← norm_mul,← smul_eq_mul,← Pi.smul_apply,← d,mulVec,dotProduct]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : I, t * ‖v i‖ := sum_le_sum fun k w => by
      rw [norm_mul]
      exact mul_le_mul (h i k) (m k w) (norm_nonneg _) ((norm_nonneg _).trans (h i k))
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]

lemma det_error (h : ∀ i j, ‖(B-1) i j‖ ≤ t) :
    ‖B.det-1‖+1 ≤ exp ((Fintype.card I:ℝ)^2 * t) := by
  have a := error_product (s:=B.charpoly.roots) (fun _ e => root_error h e)
  rw [← Matrix.det_eq_prod_roots_charpoly,
    ← (IsAlgClosed.splits B.charpoly).natDegree_eq_card_roots,
    B.charpoly_natDegree_eq_dim,← mul_assoc,← sq] at a
  exact a

end Near

end SiteCut

#print axioms SiteCut.Near.root_error
#print axioms SiteCut.Near.det_error

end FiveBox
end YMCS.Marked.FiniteLevel
