import LoopStepPauli
/-!
# Permutation and covariance on two fundamental colors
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

namespace Step
open Reference Vacuum.Forest

namespace Bundle
open scoped Kronecker

abbrev Index := Color × Color
abbrev Mat := Matrix Index Index ℂ

def exchange : Mat := fun i j => if i.swap = j then 1 else 0

lemma left (A : Mat) (i j : Index) : (exchange * A) i j = A i.swap j := by
  simp [mul_apply, exchange]

lemma right (A : Mat) (i j : Index) : (A * exchange) i j = A i j.swap := by
  have w (x : Index) : x.swap = j ↔ x = j.swap := by
    constructor <;> intro h <;> simpa using congrArg Prod.swap h
  simp [mul_apply, exchange, w]

lemma square : exchange * exchange = 1 := by
  ext i j
  rw [left]
  simp [exchange, Matrix.one_apply]

lemma hermitian : exchangeᴴ = exchange := by
  ext i j
  have w : j.swap = i ↔ i.swap = j := by
    constructor <;> intro h <;> simpa using congrArg Prod.swap h.symm
  simp [exchange, w]

lemma twist (A B : Block) : exchange * (A ⊗ₖ B) = (B ⊗ₖ A) * exchange := by
  ext ⟨i,j⟩ ⟨p,q⟩
  rw [left, right]
  simp [mul_comm]

lemma exchange_trace : exchange.trace = 2 := by
  simp only [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num [exchange]

lemma joint_trace (A B : Block) : (exchange * (A ⊗ₖ B)).trace = (A * B).trace := by
  simp only [Matrix.trace, diag_apply, left]
  simp only [Fintype.sum_prod_type, Prod.swap_prod_mk, kronecker_apply, mul_apply]
  rw [Finset.sum_comm]

end Bundle
end Step

#print axioms Step.Bundle.left
#print axioms Step.Bundle.right
#print axioms Step.Bundle.square
#print axioms Step.Bundle.hermitian
#print axioms Step.Bundle.twist
#print axioms Step.Bundle.exchange_trace
#print axioms Step.Bundle.joint_trace

end YMCS.Torus.WilsonLoop.Time
