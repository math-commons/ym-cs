import WeaveTensor
/-!
# Repeating a spin insertion over the feature index does not enlarge its norm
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
variable [DecidableEq J]

omit [Fintype I] [Fintype J] [DecidableEq J] in
lemma repeated_eq (D : Mat J) : repeatMat I D = (1:Mat I) ⊗ₖ D := by
  ext a b
  simp only [repeatMat,of_apply,kroneckerMap_apply,one_apply,ite_mul,one_mul,zero_mul]

lemma repeat_bound (D : Mat J) : ‖repeatMat I D‖ ≤ ‖D‖ := by
  rw [repeated_eq]
  refine (tensor_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  apply norm_of_square
  simp

omit [Fintype I] [Fintype J] [DecidableEq J] in
lemma repeat_adj (D : Mat J) : (repeatMat I D)ᴴ = repeatMat I Dᴴ := by
  rw [repeated_eq,repeated_eq,conjTranspose_kronecker,conjTranspose_one]

#print axioms repeat_bound
#print axioms repeat_adj

end Interlace
end YMCS.Torus.WilsonLoop.Time
