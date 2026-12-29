import OrderedHaar
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

def Wide (M : Shape) := ∀ i, 1 < (M i).val
def down (x : Site M) (i : Axis) : Site M := x - Pi.single i 1

lemma coordinate (x : Site M) (i : Axis) : down x i i = x i - 1 := by simp [down]

lemma other (x : Site M) {i j : Axis} (h : i ≠ j) : down x i j = x j := by
  simp [down,Pi.single_eq_of_ne h.symm]

lemma lower (a : Wide M) {x : Site M} {i : Axis} (b : x i ≠ 0) :
    (down x i i).val < (x i).val := by
  have d := a i
  have e := (ZMod.val_eq_zero (x i)).not.mpr b
  have t : (1 : ZMod (M i).val).val = 1 := ZMod.val_one'' (by omega)
  rw [coordinate,ZMod.val_sub (by omega : (1 : ZMod (M i).val).val ≤ (x i).val),t]
  omega

lemma step_down (x : Site M) (i : Axis) : Torus.step (down x i) i = x := by
  simp [Torus.step,down]

lemma step_other (x : Site M) {i j : Axis} (h : i ≠ j) : Torus.step x i j = x j := by
  simp [Torus.step,Pi.single_eq_of_ne h.symm]

lemma step_ne (a : Wide M) (x : Site M) (i : Axis) : Torus.step x i ≠ x := by
  intro h
  have e : x i + 1 = x i := by simpa [Torus.step] using congrFun h i
  have h₁ := congrArg ZMod.val (add_left_cancel (e.trans (add_zero _).symm))
  rw [ZMod.val_one'' (a i).ne',ZMod.val_zero] at h₁
  contradiction

abbrev Node (M : Shape) := {x : Site M // x ≠ 0}

namespace Node

lemma active (x : Node M) : (univ.filter fun i => x.val i ≠ 0).Nonempty := by
  by_contra d
  apply x.property
  funext i
  by_contra n
  exact d ⟨i,mem_filter.mpr ⟨mem_univ _,n⟩⟩

def axis (x : Node M) : Axis := max' _ x.active

lemma nz (x : Node M) : x.val x.axis ≠ 0 :=
  (mem_filter.mp (max'_mem _ x.active)).2

lemma last (x : Node M) {j : Axis} (d : x.axis < j) : x.val j = 0 := by
  by_contra k
  exact d.not_ge (le_max' _ j (mem_filter.mpr ⟨mem_univ _,k⟩))

def parent (x : Node M) := down x.val x.axis

def height (x : Site M) : ℕ := ∑ i, (x i).val

lemma decrease (h : Wide M) (x : Node M) : height x.parent < height x.val := by
  apply sum_lt_sum
  · intro i _
    by_cases e : x.axis = i
    · subst i; exact (lower h x.nz).le
    · simp only [parent,other _ e,le_refl]
  exact ⟨x.axis,mem_univ _,lower h x.nz⟩

theorem count (M : Shape) : Fintype.card (Node M) + 1 = Fintype.card (Site M) := by
  have h : 0 < Fintype.card (Site M) := Fintype.card_pos
  change Fintype.card {x : Site M // ¬ x = 0} + 1 = _
  rw [Fintype.card_subtype_compl (fun x : Site M => x = 0),
    show Fintype.card {x : Site M // x = 0} = 1 by simp]
  exact Nat.sub_add_cancel h

end Node

end
end YMCS.Torus.Vacuum.Forest
