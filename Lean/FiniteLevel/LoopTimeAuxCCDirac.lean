import LoopTimeAuxCCShift
/-!
# Charge conjugation of the original Wilson matrix and every cofactor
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

lemma dirac_dual (U : Field N) (a b : State N) :
    dirac U a b = charge a * charge b * dirac U (reverseState N b) (reverseState N a) := by
  simp only [dirac,Matrix.of_apply,Equiv.apply_eq_iff_eq,mul_sub,Finset.mul_sum]
  simp_rw [← fun r => hop_dual U r a b]
  by_cases h : a=b
  · subst b
    rw [chargeSq,one_mul]
  simp [h,Ne.symm h]

def chargeMatrix (N : Shape) : Mat (State N) := Matrix.diagonal charge

lemma charge_sq : chargeMatrix N * chargeMatrix N = 1 := by
  rw [chargeMatrix,diagonal_mul_diagonal]
  simp [chargeSq]

lemma dirac_flip (U : Field N) :
    chargeMatrix N * (dirac U)ᵀ.submatrix (reverseState N) (reverseState N) =
    dirac U * chargeMatrix N := by
  ext i j
  rw [chargeMatrix,diagonal_mul,mul_diagonal,submatrix_apply,transpose_apply,dirac_dual U i j]
  rw [mul_right_comm _ _ (charge j),mul_assoc (charge i),chargeSq,mul_one]

lemma cofactor_dual (U : Field N) (a b : State N) :
    (dirac U).adjugate a b =
    charge a * charge b * (dirac U).adjugate (reverseState N b) (reverseState N a) := by
  have v := adj_commute _ _ _ _ charge_sq (dirac_flip U)
  rw [adjugate_submatrix_equiv_self,← adjugate_transpose] at v
  have s := congrArg (fun M : Mat (State N) => M a b) v
  simp only [chargeMatrix,diagonal_mul,mul_diagonal,submatrix_apply,transpose_apply] at s
  rw [mul_right_comm, s, mul_assoc,chargeSq,mul_one]

end Aux
end Charge

#print axioms Charge.Aux.dirac_dual
#print axioms Charge.Aux.charge_sq
#print axioms Charge.Aux.dirac_flip
#print axioms Charge.Aux.cofactor_dual

end YMCS.Torus.WilsonLoop.Time
