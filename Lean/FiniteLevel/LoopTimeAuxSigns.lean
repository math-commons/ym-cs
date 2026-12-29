import LoopTimeAuxSinkOnly
/-!
# Sign conversion from source shears to invariant operators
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

variable (B C W : T n → Mat I) (x y : X I) (s t : T n)

def spinSign (p : Bool) : ℂ := if p then 1 else -1

lemma finish_diff : finishOp y - 1 = -(srcOp (ket y))ᴴ := by
  have e : finishOp y = (exterior (upShear (-(ket y))))ᴴ := by
    rw [finishOp,← ext_adj,upShear,fromBlocks_conjTranspose]
    simp [ket,bra,downShear,conjTranspose_single]
  rw [e,← conjTranspose_one,← conjTranspose_sub]
  change (srcOp (-ket y))ᴴ = _
  rw [src_negative,conjTranspose_neg]

lemma read_negH (M : T n → Mat I) (p : Bool) (V H : Mat I) :
    readOp W M p s t V (-H) = -readOp W M p s t V H := by
  have u := read_sink W M p s t V 0 0
  rw [zero_add] at u
  rw [eq_neg_iff_add_eq_zero,← read_sink,neg_add_cancel]
  exact add_right_cancel (u.symm.trans (zero_add _).symm)

lemma signed_read : spinRead B C W x s t (srcOp (ket x)) (srcOp (ket y))ᴴ =
    spinSign (upper x) * spinRead B C W x s t (startOp x - 1) (finishOp y - 1) := by
  rw [finish_diff]
  cases x with
  | inl i =>
    change _ = 1 * spinRead _ _ _ _ _ _ (srcOp (-ket (.inl i))) _
    rw [src_negative,one_mul,spinRead,spinRead,read_neg]
  | inr i =>
    change _ = (-1) * spinRead _ _ _ _ _ _ (srcOp (ket (.inr i))) _
    rw [neg_one_mul,spinRead,spinRead,read_negH,neg_neg]

end Aux
end Charge

#print axioms Charge.Aux.finish_diff
#print axioms Charge.Aux.read_negH
#print axioms Charge.Aux.signed_read

end YMCS.Torus.WilsonLoop.Time
