import WeaveTensor
import WeaveFee
/-!
# Passive determinant copies preserve the entire endpoint budget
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

lemma larger_cost (L R : Fin n → Mat I) :
    cost (fun i => L i ⊗ₖ (1:Mat J)) (fun i => R i ⊗ₖ (1:Mat J)) ≤ cost L R := by
  have o : ‖(1:Mat J)‖ ≤ 1 := norm_of_square (by simp)
  have p (A : Mat I) : ‖A ⊗ₖ (1:Mat J)‖ ≤ ‖A‖ :=
    (tensor_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) o)
  refine prod_le_prod (fun _ _ => by positivity) (fun i _ => ?_)
  exact mul_le_mul (p _) (p _) (norm_nonneg _) (norm_nonneg _)

omit [DecidableEq I] in
lemma larger_commute (h : Commute A B) (D : Mat J) :
    Commute (A ⊗ₖ (1:Mat J)) (B ⊗ₖ D) := by
  rw [Commute,SemiconjBy,← mul_kronecker_mul,← mul_kronecker_mul,h.eq,
    Matrix.one_mul,Matrix.mul_one]

#print axioms larger_cost
#print axioms larger_commute

end Interlace
end YMCS.Torus.WilsonLoop.Time
