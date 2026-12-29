import LoopTimeAuxCCSum
/-!
# A directed path of prescribed temporal length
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

def cyc (n a : ℕ) : T n := ⟨a%(n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

lemma cyc_val (a : ℕ) : (cyc n a).val = a%(n+1) := rfl

lemma cyc_index (i : T n) : cyc n i.val = i := by
  apply Fin.ext
  rw [cyc_val,Nat.mod_eq_of_lt i.isLt]

def pathFrom (a : ℕ) : ℕ → Line N
  | 0 => 1
  | l+1 => pathFrom a l * v (cyc n (a+l))

lemma path_zero (t : T n) : pathFrom v 0 t.val = follow 1 v t := by
  induction t using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [Fin.val_succ,pathFrom,follow_succ]
    have a : cyc n (0+i.val) = i.castSucc := by
      rw [zero_add]
      exact cyc_index i.castSucc
    rw [a]
    exact congrArg (fun M => M * v i.castSucc) ih

lemma path_through (t : T n) : pathFrom v 0 (t.val+1) = through v t := by
  rw [pathFrom,through,path_zero]
  rw [zero_add,cyc_index]

end Aux
end Charge

#print axioms Charge.Aux.cyc_val
#print axioms Charge.Aux.cyc_index
#print axioms Charge.Aux.path_zero
#print axioms Charge.Aux.path_through

end YMCS.Torus.WilsonLoop.Time
