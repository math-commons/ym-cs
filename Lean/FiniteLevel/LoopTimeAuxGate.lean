import LoopTimeAuxInvariantPair
/-!
# Invariant source and sink matrices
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

abbrev Joint (N : Shape) := Many (Row N) × Hub
def openGate (p : Bool) (x : Base N) : Mat (Joint N) :=
  ∑ c, create p x c ⊗ₖ ignite c
def closeGate (p : Bool) (x : Base N) : Mat (Joint N) := (openGate p x)ᴴ

lemma closeGate_sum (p : Bool) (x : Base N) :
    closeGate p x = ∑ c, (create p x c)ᴴ ⊗ₖ release c := by
  simp only [closeGate,openGate,conjTranspose_sum,conjTranspose_kronecker,release]

lemma openGate_comm (p : Bool) (x : Base N) (g : Line N) :
    coupled x g * openGate p x = openGate p x * coupled x g := by
  rw [openGate,coupled,Finset.mul_sum]
  simp only [← mul_kronecker_mul,create_cov,dual_cov]
  simp only [mul_kronecker_mul,← Finset.sum_mul,inv_tensor]

lemma closeGate_comm (p : Bool) (x : Base N) (g : Line N) :
    coupled x g * closeGate p x = closeGate p x * coupled x g := by
  have h := congrArg Matrix.conjTranspose (openGate_comm p x g⁻¹)
  have c := rotation_tensor (spin_rotation (D:=Base N)) (dual_rotation x)
  have d : Rotation _ _ (coupled x) := c
  rw [conjTranspose_mul,conjTranspose_mul,d.inverse,inv_inv] at h
  exact h.symm

end Aux
end Charge

#print axioms Charge.Aux.closeGate_sum
#print axioms Charge.Aux.openGate_comm
#print axioms Charge.Aux.closeGate_comm

end YMCS.Torus.WilsonLoop.Time
