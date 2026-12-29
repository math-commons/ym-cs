import LoopTimeAuxPulse
/-!
# The auxiliary cycle inserts a separated outer product with a known half sign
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

variable (P Q : T n → Mat I) (s t : T n)
    (v w : Matrix I Unit ℂ) (u : Matrix Unit I ℂ)

def sign (s t : T n) := halfSign n ((),s) ((),t)

lemma sign_abs (s t : T n) : ‖sign s t‖ = 1/2 := by
  rw [sign,halfSign_eq]
  split <;> simp

omit [DecidableEq I] in
lemma pulse_entry (i j : I × T n) :
    ((V P (pulseAt s v) - V Q (pulseAt s w)) * halfSign n *
      blockDiagonal (pulseAt t u)) i j =
      (if i.2=s then (P s*v-Q s*w) i.1 () else 0) * sign s t *
        (if j.2=t then u () j.1 else 0) := by
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem ((),t) (mem_univ _)]
  · rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem ((),s) (mem_univ _)]
    · by_cases h : i.2 = s <;>
        simp [Matrix.sub_apply,pulse_column,pulse_row,sign,h]
    intro a _ b
    simp [pulse_column,b]
  intro a _ b
  simp [pulse_row,b]

end Aux
end Charge

#print axioms Charge.Aux.sign_abs
#print axioms Charge.Aux.pulse_entry

end YMCS.Torus.WilsonLoop.Time
