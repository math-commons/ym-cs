import LoopTimeAuxCreateBound
import WeaveTensor
/-!
# Contraction bound for the paired source and sink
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
open scoped MatrixOrder Matrix.Norms.L2Operator
open YMCS.StripPrice.Cut (frame Frame)
open WilsonSlice (Mat)
variable {I : Type} [Fintype I] [DecidableEq I] {A P S : Mat I} {c : ℝ}

namespace Aux

open Plane YMCS.TimeCycle
open scoped Kronecker
variable {n : ℕ}

lemma ignite_contract (i : Color) : ‖ignite i‖ ≤ 1 := by
  apply gram_bound
  simp [ignite,conjTranspose_single]

omit [DecidableEq I] in
lemma tensor_orthogonal (a b : Mat I) {i j : Color} (h : i ≠ j) :
    (a ⊗ₖ ignite i)ᴴ * (b ⊗ₖ ignite j) = 0 := by
  have w : (ignite i)ᴴ * ignite j = 0 := by
    rw [ignite,ignite,conjTranspose_single,Matrix.single_mul_single_of_ne _ _ _ _
      (show active i ≠ active j from by simp [active,h])]
  rw [conjTranspose_kronecker,← mul_kronecker_mul,w,kronecker_zero]

lemma joint_bound (F : Color → Mat I) (b : ∀ i, ‖F i‖ ≤ 1) :
    ‖∑ i, F i ⊗ₖ ignite i‖ ≤ Real.sqrt 2 := by
  have a (i : Color) : ‖F i ⊗ₖ ignite i‖ ≤ 1 :=
    Interlace.tensor_contract (b i) (ignite_contract i)
  apply Real.le_sqrt_of_sq_le
  rw [sq,← norm_gram,Fin.sum_univ_two,conjTranspose_add,Matrix.add_mul,Matrix.mul_add,
    Matrix.mul_add,tensor_orthogonal _ _ (by decide : (0:Color) ≠ 1),
    tensor_orthogonal _ _ (by decide : (1:Color) ≠ 0),add_zero,zero_add]
  apply (norm_add_le _ _).trans
  rw [norm_gram,norm_gram]
  exact (add_le_add (mul_le_one₀ (a 0) (norm_nonneg _) (a 0))
    (mul_le_one₀ (a 1) (norm_nonneg _) (a 1))).trans (by norm_num)

lemma openGate_bound (p : Bool) (x : Base N) : ‖openGate p x‖ ≤ Real.sqrt 2 :=
  joint_bound _ (create_bound p x)

lemma closeGate_bound (p : Bool) (x : Base N) : ‖closeGate p x‖ ≤ Real.sqrt 2 := by
  change ‖star (openGate p x)‖ ≤ _
  rw [norm_star]
  exact openGate_bound p x

end Aux
end Charge

#print axioms Charge.Aux.ignite_contract
#print axioms Charge.Aux.tensor_orthogonal
#print axioms Charge.Aux.joint_bound
#print axioms Charge.Aux.openGate_bound
#print axioms Charge.Aux.closeGate_bound

end YMCS.Torus.WilsonLoop.Time
