import NearestPath
/-!
# Short closed paths lift to balanced words on every rectangular torus
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace LocalDet
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
open WilsonFree
variable {N : Shape}

open Vacuum (defect)
open Ward.Path RootCount

open Vacuum.Forest
open LatticePaths

local instance : BEq Dir := instBEqOfDecidableEq

lemma travel (U : Field N) (w : List Dir) (i : Axis) :
    ((w.map (links U).shift).sum) i =
      (w.count (i,false) : ZMod (N i).val) - (w.count (i,true) : ZMod (N i).val) := by
  induction w with
  | nil => simp
  | cons d w ih =>
    rcases d with ⟨j,b⟩
    rw [List.map_cons,List.sum_cons,Pi.add_apply,ih]
    by_cases e : i = j
    · subst j
      cases b <;> simp [Torus.links] <;> abel
    · cases b <;> simp [Torus.links,Ne.symm e]

theorem short_balanced {U : Field N} {o : Site N} {w : List Dir}
    (endEq : (links U).endAt o w = o) (u : ∀ i, w.length < (N i).val) :
    (links U).balanced w := by
  have t : (w.map (links U).shift).sum = 0 := add_left_cancel
    (endEq.trans (add_zero o).symm)
  rintro ⟨i,b⟩
  have e := travel U w i
  rw [t,Pi.zero_apply,eq_comm,sub_eq_zero] at e
  have c := congrArg ZMod.val e
  rw [ZMod.val_natCast_of_lt (List.count_le_length.trans_lt (u i)),
    ZMod.val_natCast_of_lt (List.count_le_length.trans_lt (u i))] at c
  cases b
  · exact c
  · exact c.symm

lemma balanced_compare {U : Field N} {o : Site N} {p q : List Dir}
    (e : (links U).endAt o p = (links U).endAt o q)
    (u : ∀ i, p.length + q.length < (N i).val) :
    (links U).balanced (p ++ (links U).backward q) := by
  apply short_balanced (o:=o)
  · have d : (links U).endAt o (p ++ (links U).backward q) =
      (links U).endAt ((links U).endAt o p) ((links U).backward q) := by
      simp [Links.endAt,add_assoc]
    rw [d,e]
    exact ((links U).reverse_along o q).2
  · simpa [Links.backward] using u

end LocalDet

#print axioms LocalDet.travel
#print axioms LocalDet.short_balanced
#print axioms LocalDet.balanced_compare

end FiveBox
end YMCS.Marked.FiniteLevel
