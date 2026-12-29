import LoopTimeAuxCCWalk
/-!
# The cyclic suffix as an ordinary temporal path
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

lemma path_split (a l : ℕ) :
    pathFrom v 0 a * pathFrom v a l = pathFrom v 0 (a+l) := by
  induction l with
  | zero => simp [pathFrom]
  | succ l ih =>
    rw [pathFrom,Nat.add_succ,pathFrom,zero_add,← mul_assoc,ih]

lemma path_congr (v w : T n → Line N) (a b l : ℕ)
    (h : ∀ j, j < l → v (cyc n (a+j)) = w (cyc n (b+j))) :
    pathFrom v a l = pathFrom w b l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [pathFrom,pathFrom,ih (fun j h' => h j (Nat.lt_succ_of_lt h')),h l (Nat.lt_succ_self _)]

lemma tail_prefix (s : T n) : pathFrom (tailLinks v s) 0 s.val = 1 := by
  rw [path_zero]
  have h (r : T n) : r ≤ s → follow 1 (tailLinks v s) r = 1 := by
    induction r using Fin.induction with
    | zero => intro; rfl
    | succ i ih =>
      intro a
      have d : i.castSucc < s := Fin.castSucc_lt_succ.trans_le a
      rw [follow_succ,ih d.le,tailLinks,if_neg d.not_ge,mul_one]
  exact h _ le_rfl

lemma tail_path (s : T n) :
    through (tailLinks v s) (Fin.last n) = pathFrom v s.val (n+1-s.val) := by
  have a := path_split (tailLinks v s) s.val (n+1-s.val)
  rw [tail_prefix,one_mul,Nat.add_sub_of_le s.isLt.le] at a
  rw [← path_through,Fin.val_last,← a]
  apply path_congr
  intro j h
  have b : s ≤ (cyc n (s.val+j)) := by
    rw [Fin.le_def,cyc_val,Nat.mod_eq_of_lt (by omega)]
    omega
  rw [tailLinks,if_pos b]

end Aux
end Charge

#print axioms Charge.Aux.path_split
#print axioms Charge.Aux.path_congr
#print axioms Charge.Aux.tail_prefix
#print axioms Charge.Aux.tail_path

end YMCS.Torus.WilsonLoop.Time
