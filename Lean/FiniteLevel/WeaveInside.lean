import WeaveInner
/-!
# Tensor stability of spin contractions and multiplication by arbitrary nonnegative weights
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


open scoped Kronecker
variable [DecidableEq J] {D E : Mat J}

lemma Inside.free (a : ‖A‖ ≤ 1) : Inside 1 A :=
  ⟨1,A,a,by simp,by simp⟩

lemma Inside.same (p : A.PosSemidef) : Inside A A := by
  obtain ⟨R,e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (nonneg_iff_posSemidef.mpr p)
  exact ⟨R,1,norm_of_square (by simp),e,by rw [Matrix.mul_one]; exact e⟩

lemma Inside.tensor (a : Inside A B) (d : Inside D E) :
    Inside (A ⊗ₖ D) (B ⊗ₖ E) := by
  obtain ⟨P,W,w,rfl,rfl⟩ := a
  obtain ⟨R,Y,y,rfl,rfl⟩ := d
  exact ⟨P ⊗ₖ R,W ⊗ₖ Y,tensor_contract w y,
    by rw [conjTranspose_kronecker,mul_kronecker_mul],
    by rw [conjTranspose_kronecker,mul_kronecker_mul,mul_kronecker_mul]⟩

lemma Inside.scale (a : Inside A B) {c : ℝ} (h : 0 ≤ c) :
    Inside ((c:ℂ) • A) ((c:ℂ) • B) := by
  obtain ⟨P,W,w,rfl,rfl⟩ := a
  refine ⟨(Real.sqrt c:ℂ) • P,W,w,?_,?_⟩ <;>
    simp only [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,smul_mul_assoc,
      mul_smul_comm,smul_smul,← Complex.ofReal_mul,Real.mul_self_sqrt h]

#print axioms Inside.same
#print axioms Inside.tensor
#print axioms Inside.scale

end Interlace
end YMCS.Torus.WilsonLoop.Time
