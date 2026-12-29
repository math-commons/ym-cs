import LoopTimeChargeVariation
/-!
# Ward identity for conjugation variation of a Wilson coefficient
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

variable {q : ℂ}

lemma identity (h : q * conj q = 1) (m : ℕ) (U : SU) :
    (∫ g, variation q m (conjugate g U) ∂haar) = 0 := by
  have a := (rotate_test h m U).mean haar
  have b (t : ℝ) : (∫ g, test m (conjugate (turnBy h t) (conjugate g U)) ∂haar) =
      ∫ g, test m (conjugate g U) ∂haar := by
    rw [← integral_mul_left_eq_self (fun g => test m (conjugate g U)) (turnBy h t)]
    simp [conjugate,mul_assoc]
  rw [funext b] at a
  exact a.unique (hasDerivAt_const _ _)

lemma variation_cont (q : ℂ) (m : ℕ) : Continuous (variation q m) := by
  have a (i j : Color) : Continuous (fun U : SU => U.val i j) := continuous_subtype_val.matrix_elem _ _
  exact (((continuous_const.mul ((a 0 0).pow _)).mul
    ((continuous_const.mul (a 1 0)).add (continuous_const.mul (a 0 1)))).mul (a 0 1)).add
      (((a 0 0).pow _).mul (continuous_const.mul ((a 1 1).sub (a 0 0))))

end Charge

#print axioms Charge.identity
#print axioms Charge.variation_cont

end YMCS.Torus.WilsonLoop.Time
