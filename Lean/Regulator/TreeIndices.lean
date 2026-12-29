import CellWords
import PatchContinuity
open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum
open Prediction
noncomputable section
variable {M : Shape} {l : ℕ+}


open MeasureTheory
open scoped Classical
namespace Slice
open Cells Schur.Estimate LatticePaths

abbrev Edge (l : ℕ+) (M : Shape) := Site (fine l M) × Axis

def Root (l : ℕ+) (M : Shape) (x : Site (fine l M)) :=
  ∀ i, ((residue l M x) i).val = 0

abbrev Node (l : ℕ+) (M : Shape) := {x // ¬ Root l M x}

lemma empty_of_root {x : Site (fine l M)} (h : Root l M x) : tree l M x = [] := by
  have e (i) : (x i).val % l.val = 0 := h i
  simp [tree,ordered,axisWord,e]

lemma root_at (y : Site M) : Root l M (start l y) := by
  intro i
  simp [residue,start_val]

lemma corner_of_root {x : Site (fine l M)} (h : Root l M x) : start l (parent l M x) = x := by
  have e := endpoint (l := l) (M := M) x
  simpa [empty_of_root h, TreeQuotient.offset] using e

def last (x : Node l M) : Axis :=
  if (residue l M x.val 2).val ≠ 0 then 2 else
  if (residue l M x.val 1).val ≠ 0 then 1 else 0

lemma last_ne (x : Node l M) : (residue l M x.val (last x)).val ≠ 0 := by
  unfold last
  split_ifs with h k
  · exact h
  · exact k
  · intro z
    exact x.property (by intro i; fin_cases i <;> first | exact z | exact not_not.mp k |
      exact not_not.mp h)

def prev (x : Node l M) := x.val - d _ (last x)
def incoming (x : Node l M) : Edge l M := (prev x,last x)

lemma arrive (x : Node l M) : prev x + d _ (last x) = x.val := sub_add_cancel _ _

lemma incoming_inj : Function.Injective (incoming (l := l) (M := M)) := by
  intro x y h
  have e := congrArg (fun e : Edge l M => e.1 + d _ e.2) h
  exact Subtype.ext ((arrive _).symm.trans (e.trans (arrive _)))

lemma advance_prev (x : Node l M) :
    residue l M x.val = advance (residue l M (prev x)) (last x) := by
  rw [← residue_next,arrive]

lemma inside (x : Node l M) : ¬crosses (residue l M (prev x)) (last x) := by
  intro h
  apply last_ne x
  rw [advance_prev]
  simp only [advance,if_true]
  rw [show (residue l M (prev x) (last x)).val + 1 = l.val from h,Nat.mod_self]

lemma same_cell (x : Node l M) : start l (parent l M (prev x)) = start l (parent l M x.val) := by
  have h := corners (l := l) (M := M) (prev x) (last x)
  rw [arrive,jump,if_neg (inside x)] at h
  simpa [TreeQuotient.offset] using h.symm

lemma counts (x : Node l M) (j : Axis) :
    (residue l M x.val j).val =
      (residue l M (prev x) j).val + if j = last x then 1 else 0 := by
  rw [advance_prev]
  by_cases e : j = last x
  · subst j
    have h := Nat.lt_of_le_of_ne (residue l M (prev x) (last x)).isLt (inside x)
    simp [advance,Nat.mod_eq_of_lt h]
  · simp [advance,e]

lemma tree_last (x : Node l M) :
    tree l M x.val = tree l M (prev x) ++ [(last x,false)] := by
  have e (j) : (x.val j).val % l.val =
      ((prev x) j).val % l.val + if j = last x then 1 else 0 := counts x j
  have a := e 0
  have b := e 1
  have c := e 2
  unfold last at a b c ⊢
  simp only [residue] at a b c ⊢
  split_ifs at * <;> simp_all [tree,ordered,axisWord,List.replicate_succ']

end Slice

end
end YMCS.Torus.Vacuum
