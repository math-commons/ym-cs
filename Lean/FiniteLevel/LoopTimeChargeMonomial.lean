import LoopTimeChargeOrthogonal
/-!
# The fundamental matrix coefficient to arbitrary powers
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

def monomial (m : ℕ) (A : SU) := A.val 0 0 ^ m

lemma rated_monomial (m : ℕ) : Rated (monomial m) (2^m) := by
  have h : Rated (fun A : SU => A.val 0 0) 2 := by
    refine ⟨Color,inferInstance,fun i A => A.val 0 i,by simp [Color],
      fun _ => continuous_subtype_val.matrix_elem _ _,?_⟩
    intro A B
    change (B.val * A.valᴴ) 0 0 = _
    rw [Matrix.mul_apply]
    apply sum_congr rfl
    intro i _
    rw [conjTranspose_apply,Complex.star_def,mul_comm]
  exact h.pow m

lemma monomial_cont (m : ℕ) : Continuous (monomial m) := (rated_monomial m).positive.cont

lemma monomial_bound (m : ℕ) (A : SU) : ‖monomial m A‖ ≤ 1 := by
  rw [monomial,norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (entry_le A.property _ _)

lemma monomial_one (m : ℕ) : monomial m 1 = 1 := by
  change (1 : Matrix Color Color ℂ) 0 0 ^ m = 1
  simp

lemma monomial_lower (m : ℕ) :
    (1/4^m:ℝ) ≤ (∫ h, constantPiece (monomial m) (2^m) h ∂haar).re := by
  haveI := right_invariant haar
  have q := Rated.piece_lower haar (rated_monomial m) (by positivity) (monomial_one m)
  push_cast at q
  rw [← pow_mul,mul_comm m, pow_mul,show (2:ℝ)^2 = 4 by norm_num] at q
  exact q

end Charge

#print axioms Charge.rated_monomial
#print axioms Charge.monomial_cont
#print axioms Charge.monomial_bound
#print axioms Charge.monomial_one
#print axioms Charge.monomial_lower

end YMCS.Torus.WilsonLoop.Time
