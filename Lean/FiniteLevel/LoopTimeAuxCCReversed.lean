import LoopTimeAuxCCExtent
/-!
# The reflected temporal position including zero and full winding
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

variable (v : T n → Line N)

lemma opposite_extent (p : Bool) (t : T n) :
    extent (!p) (Fin.rev t) = n+1 - extent p t := by
  cases p <;> simp [extent,Fin.val_rev]
  omega

lemma temporal_reverse (x : Base N) (p : Bool) (t : T n) :
    backLine v x p 0 t =
    (pathFrom v (extent p t) (n+1-extent p t) x)⁻¹ := by
  rw [backLine,reverse_zero]
  cases p
  · simp [extent]
  rw [if_pos rfl,← _root_.mul_inv_rev,← Pi.mul_apply,drop_first]
  simp only [extent,if_true]
  rw [show n-t.val+1=n+1-t.val by have h := t.isLt;omega]

lemma temporal_reversed (x : Base N) (p : Bool) (t : T n) :
    backLine v x (!p) 0 (Fin.rev t) =
    (pathFrom v (n+1-extent p t) (extent p t) x)⁻¹ := by
  rw [temporal_reverse,opposite_extent,Nat.sub_sub_self (extent_le _ _)]

lemma landing_time (p : Bool) (t : T n) : landing p t = cyc n (extent p t) := by
  cases p
  · cases t using Fin.lastCases with
    | last =>
      simp only [landing,extent,Bool.false_eq_true,if_false,finRotate_last,Fin.val_last]
      apply Fin.ext
      simp [cyc_val]
    | cast i =>
      rw [landing,if_neg (by decide : false ≠ true),
        show finRotate (n+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]
      exact (cyc_index i.succ).symm
  exact (cyc_index t).symm

end Aux
end Charge

#print axioms Charge.Aux.opposite_extent
#print axioms Charge.Aux.temporal_reverse
#print axioms Charge.Aux.temporal_reversed
#print axioms Charge.Aux.landing_time

end YMCS.Torus.WilsonLoop.Time
