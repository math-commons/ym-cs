import LoopTimeAuxIgnite
/-!
# An invariant pair from a color and its dual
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

namespace Aux
open YMCS.TimeCycle
variable [DecidableEq I] [DecidableEq J] {n : ℕ}

open Plane YMCS.TimeCycle
open scoped Kronecker
variable {n : ℕ}

lemma inv_coeff (g : SU) (x y : Color → ℂ) :
    ∑ c, (g.val 0 c * x 0 + g.val 1 c * x 1) *
        (conj (g.val 0 c) * y 0 + conj (g.val 1 c) * y 1) =
    ∑ c, x c * y c := by
  have u (a b : Color) := congrArg (fun M : Mat Color => M a b) (colour_data g).2.2
  simp [Fin.sum_univ_two]
  have a := u 0 0
  have b := u 0 1
  have c := u 1 0
  have d := u 1 1
  simp [Matrix.mul_apply] at a b c d
  linear_combination x 0 * y 0 * a + x 0 * y 1 * b + x 1 * y 0 * c + x 1 * y 1 * d

omit [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] in
lemma inv_tensor (g : SU) (x : Color → Mat I) (y : Color → Mat J) :
    ∑ c, ((g.val 0 c • x 0 + g.val 1 c • x 1) ⊗ₖ
        (conj (g.val 0 c) • y 0 + conj (g.val 1 c) • y 1)) =
    ∑ c, x c ⊗ₖ y c := by
  ext ⟨a,b⟩ ⟨i,j⟩
  simp only [Matrix.sum_apply,kronecker_apply,Matrix.add_apply,Matrix.smul_apply]
  exact inv_coeff g (fun c => x c a i) (fun c => y c b j)

end Aux
end Charge

#print axioms Charge.Aux.inv_coeff
#print axioms Charge.Aux.inv_tensor

end YMCS.Torus.WilsonLoop.Time
