import WickSeparation

/-!
# Normal ordering, equal colors and a single orientation per Wick contraction
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight.Wick
variable {m : ℕ} {R X Y t : ℝ}

def other (a : Leg m) : Leg m := (a.1,!a.2.1,a.2.2)

def apart (a b : Leg m) := a.1 ≠ b.1 ∨ a.2.1 ≠ b.2.1

def first (a b : Leg m) := if a.2.1 = b.2.1 then a.1 < b.1 else a.2.1 = false

def legal (c : Colors m) (f : Leg m → Leg m) :=
  Function.Involutive f ∧ (∀ a, apart a (f a)) ∧ ∀ a, c a.1 a.2.1 = c (f a).1 (f a).2.1

abbrev Matching (m : ℕ) := {q : Colors m × (Leg m → Leg m) // legal q.1 q.2}

lemma opposite {a b : Leg m} (d : apart a b) : first a b ↔ ¬first b a := by
  by_cases h : a.2.1=b.2.1
  · have y := d.resolve_right (not_not.mpr h)
    rw [first,if_pos h,first,if_pos h.symm,not_lt,lt_iff_le_and_ne]
    exact and_iff_left y
  rw [first,if_neg h,first,if_neg (Ne.symm h)]
  cases i : a.2.1 <;> cases j : b.2.1 <;> simp [i,j] at h ⊢

lemma other_other (a : Leg m) : other (other a) = a := by simp [other]

def aligned (c : Fin m → Fin 3) : Matching m :=
  ⟨(fun i _ => c i,other),other_other,fun a => Or.inr (by cases a with
    | mk i p => rcases p with ⟨b,j⟩; cases b <;> simp [other]),fun _ => rfl⟩

lemma aligned_inj (m : ℕ) : Function.Injective (aligned (m:=m)) := by
  intro i j h
  funext a
  exact congrArg (fun q => q.val.1 a false) h

#print axioms opposite
#print axioms other_other
#print axioms aligned_inj

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight.Wick
