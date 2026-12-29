import LoopTimeAuxSDProfiles
/-!
# SU(2) charge conjugation signs in the color and Clifford factors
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

def flip : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
def parity (i : Fin 2) : ℂ := if i=0 then 1 else -1

def reverseState (N : Shape) : State N ≃ State N :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr flip flip)

def charge (a : State N) := parity a.2.1 * parity a.2.2

lemma paritySq (i : Fin 2) : parity i * parity i = 1 := by
  fin_cases i <;> simp [parity]

lemma chargeSq (a : State N) : charge a * charge a = 1 := by
  rw [charge,mul_mul_mul_comm,paritySq,paritySq,mul_one]

lemma color_signed (A : SU) (i j : Color) :
    A.val i j = parity i * parity j * star (A.val (flip i) (flip j)) := by
  fin_cases i <;> fin_cases j <;>
    simp [flip,parity,(quaternion A).1,(quaternion A).2]

lemma gamma_signed (r : Axis) (i j : Torus.Spin) :
    (1-gamma r) i j / 2 = parity i * parity j * ((1+gamma r) (flip j) (flip i) / 2) := by
  fin_cases r <;> fin_cases i <;> fin_cases j <;>
    norm_num [gamma,parity,flip,Matrix.one_apply] <;> ring

lemma gamma_signed_rev (r : Axis) (i j : Torus.Spin) :
    (1+gamma r) i j / 2 = parity i * parity j * ((1-gamma r) (flip j) (flip i) / 2) := by
  fin_cases r <;> fin_cases i <;> fin_cases j <;>
    norm_num [gamma,parity,flip,Matrix.one_apply] <;> ring

end Aux
end Charge

#print axioms Charge.Aux.paritySq
#print axioms Charge.Aux.chargeSq
#print axioms Charge.Aux.color_signed
#print axioms Charge.Aux.gamma_signed
#print axioms Charge.Aux.gamma_signed_rev

end YMCS.Torus.WilsonLoop.Time
