import LoopTimeChargeWard
/-!
# Combining two Ward variations using unit determinant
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

def relation (m : ℕ) (U : SU) :=
  ((m:ℂ)+1) * U.val.trace * monomial m U -
  m * monomial (m-1) U - ((m:ℂ)+2) * monomial (m+1) U

lemma two_rotations (m : ℕ) (U : SU) :
    variation 1 m U - Complex.I * variation Complex.I m U = 2 * relation m U := by
  have d := (colour_data U).1
  rw [det_fin_two] at d
  have p : (m:ℂ) * U.val 0 0 ^ (m-1) * U.val 0 0 = m * U.val 0 0 ^ m := by
    cases m
    · simp
    · rw [Nat.succ_sub_one,pow_succ,mul_assoc]
  simp only [variation,firstVar,secondVar,map_one,Complex.conj_I,relation,trace_fin_two,
    monomial,pow_succ]
  let a := U.val 0 0
  let b := U.val 0 1
  let c := U.val 1 0
  let e := U.val 1 1
  linear_combination -2 * m * a ^ (m-1) * d + 2 * e * p -
    (m * a ^ (m-1) * (c-b) * b + a^m*(e-a)) * Complex.I_sq

end Charge

#print axioms Charge.two_rotations

end YMCS.Torus.WilsonLoop.Time
