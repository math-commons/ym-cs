import WeaveSquare
/-!
# Tensoring endpoint operators costs at most the product of their norms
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
variable [DecidableEq J] {D : Mat J}

lemma tensor_contract (a : ‖A‖ ≤ 1) (d : ‖D‖ ≤ 1) :
    ‖A ⊗ₖ D‖ ≤ 1 := by
  apply norm_of_square
  rw [conjTranspose_kronecker,← mul_kronecker_mul,← sub_nonneg,nonneg_iff_posSemidef]
  have h := ((defect a).kronecker (PosSemidef.one (n:=J))).add
    ((posSemidef_conjTranspose_mul_self A).kronecker (defect d))
  have e : (1:Mat (I × J)) - ((Aᴴ*A) ⊗ₖ (Dᴴ*D)) =
      ((1-Aᴴ*A) ⊗ₖ (1:Mat J)) + ((Aᴴ*A) ⊗ₖ (1-Dᴴ*D)) := by
    conv_lhs => lhs; rw [← one_kronecker_one]
    ext x y
    simp only [Matrix.sub_apply,Matrix.add_apply,kroneckerMap_apply]
    ring
  rw [e]
  exact h

theorem tensor_norm (A : Mat I) (D : Mat J) : ‖A ⊗ₖ D‖ ≤ ‖A‖ * ‖D‖ := by
  obtain ⟨U,u,e⟩ := flatten A
  obtain ⟨V,v,f⟩ := flatten D
  have g : A ⊗ₖ D = (‖A‖ * ‖D‖) • (U ⊗ₖ V) := by
    conv_lhs => rw [e,f]
    ext x y
    simp only [kroneckerMap_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_mul]
    ring
  rw [g,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (tensor_contract u v)

#print axioms tensor_contract
#print axioms tensor_norm

end Interlace
end YMCS.Torus.WilsonLoop.Time
