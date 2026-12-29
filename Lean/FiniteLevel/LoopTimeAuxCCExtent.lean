import LoopTimeAuxCCTail
/-!
# Exact length and start of both transported spin arcs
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

def extent (p : Bool) (t : T n) := if p then t.val else t.val+1

lemma extent_le (p : Bool) (t : T n) : extent p t ≤ n+1 := by
  unfold extent
  split
  · exact t.isLt.le
  exact t.isLt

lemma temporal_forward (x : Base N) (p : Bool) (t : T n) :
    physicalLine v x p 0 t = pathFrom v 0 (extent p t) x := by
  have a : tailLinks v 0 = v := by funext i; rw [tailLinks,if_pos (Fin.zero_le _)]
  rw [physicalLine,segment,if_pos (Fin.zero_le _),a,through,Pi.mul_apply]
  cases p
  · rw [extent,if_neg (by decide : false ≠ true),mul_one,if_neg (by decide : false ≠ true),path_through]
    rfl
  rw [extent,if_pos rfl,if_pos rfl,mul_inv_cancel_right,path_zero]

lemma reverse_zero (x : Base N) (t : T n) :
    reverseSegment v x 0 t = (pathFrom v (t.val+1) (n-t.val) x)⁻¹ := by
  have b : (finRotate (n+1)).symm 0 = Fin.last n :=
    (Equiv.symm_apply_eq _).mpr finRotate_last.symm
  rw [reverseSegment,b]
  cases t using Fin.lastCases with
  | last => simp [pathFrom]
  | cast i =>
    rw [show finRotate (n+1) i.castSucc = i.succ from finRotate_of_lt i.isLt,
      if_neg (Fin.succ_ne_zero i).symm,segment,if_pos (Fin.le_last _),tail_path,
      Fin.val_castSucc,Fin.val_succ,Nat.succ_sub_succ_eq_sub]

lemma drop_first (t : T n) (l : ℕ) :
    v t * pathFrom v (t.val+1) l = pathFrom v t.val (l+1) := by
  induction l with
  | zero => simp [pathFrom,cyc_index]
  | succ l ih =>
    conv_rhs => rw [pathFrom]
    rw [pathFrom,← mul_assoc,ih,show t.val+1+l=t.val+(l+1) by omega]

end Aux
end Charge

#print axioms Charge.Aux.extent_le
#print axioms Charge.Aux.temporal_forward
#print axioms Charge.Aux.reverse_zero
#print axioms Charge.Aux.drop_first

end YMCS.Torus.WilsonLoop.Time
