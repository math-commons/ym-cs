import LoopTimeChargeInterchange
/-!
# Class average of the highest-weight matrix coefficient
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

def conjugate (g U : SU) := g * U * g⁻¹

def character (m : ℕ) (U : SU) := ∫ g, monomial m (conjugate g U) ∂haar

lemma char_cont (m : ℕ) : Continuous (character m) := by
  apply Bridge.cont
  have a := monomial_cont m
  unfold Function.uncurry conjugate
  fun_prop

lemma char_bound (m : ℕ) (U : SU) : ‖character m U‖ ≤ 1 := by
  simpa [character] using norm_integral_le_of_norm_le_const (μ:=haar)
    (f:=fun g => monomial m (conjugate g U))
    (Eventually.of_forall (fun _ => monomial_bound _ _))

lemma char_invariant (m : ℕ) (g U : SU) : character m (conjugate g U) = character m U := by
  haveI := right_invariant haar
  rw [character,character,← integral_mul_right_eq_self (fun a => monomial m (conjugate a U)) g]
  simp [conjugate,mul_assoc]

lemma pair_mean_id (m : ℕ) (U : SU) :
    (∫ h, coincident (monomial m) h U ∂haar) = monomial m U * conj (character m U) := by
  rw [character,← integral_conj,← integral_const_mul]
  rfl

end Charge

#print axioms Charge.char_cont
#print axioms Charge.char_bound
#print axioms Charge.char_invariant
#print axioms Charge.pair_mean_id

end YMCS.Torus.WilsonLoop.Time
