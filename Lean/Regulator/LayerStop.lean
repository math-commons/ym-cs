import LayerPhase
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}

variable {P : Kernel N} {m : ℕ}

open Cells
variable {l : ℕ+} {M : Shape} {i j : Axis}

variable {φ : Site N → ZMod l.val} {d : ZMod l.val}

lemma Advances.stopped (p : Advances φ d A) :
    Advances φ d ((1-keep φ)*A) := by
  intro a b h
  apply p
  intro w
  apply h
  rw [sub_mul,one_mul,keep,Matrix.sub_apply,screen_left,w,ite_self,sub_zero]

lemma leaves {a b : State N} (h : ((1-keep φ)*A) a b ≠ 0) : φ a.1 ≠ 0 := by
  intro w
  apply h
  rw [sub_mul,one_mul,keep,Matrix.sub_apply,screen_left,if_pos w,sub_self]

lemma Advances.nil (p : Advances φ d A)
    (hit : ∀ u : ZMod l.val, ∃ r : ℕ, r < l.val ∧ u + r*d = 0) :
    ((1-keep φ)*A)^l.val = 0 := by
  ext a b
  rw [Matrix.zero_apply]
  by_contra w
  obtain ⟨r,h,x⟩ := hit (φ a.1)
  obtain ⟨j,jh⟩ := Nat.exists_eq_add_of_le (show r+1 ≤ l.val from h)
  rw [jh,pow_add,pow_succ] at w
  obtain ⟨c,y,_⟩ := walk_mul w
  obtain ⟨v,g,q⟩ := walk_mul y
  exact leaves q ((p.stopped.power r a v g).trans x)

lemma Advances.seam (p : Advances φ d A) :
    keep φ * A^l.val = A^l.val * keep φ := by
  apply screen_commute
  intro a b h
  rw [p.power l.val _ _ h,ZMod.natCast_self,zero_mul,add_zero]

lemma Advances.separate (p : Advances φ d A) (n : ℕ) (h : (n:ZMod l.val)*d ≠ 0) :
    keep φ * A^n * keep φ = 0 := by
  ext a b
  rw [keep,screen_right,screen_left,Matrix.zero_apply]
  split
  · rename_i q
    split
    · rename_i g
      by_contra w
      have e := p.power n a b w
      exact h (by rw [g,q,zero_add] at e; exact e.symm)
    · rfl
  · rfl
end
end YMCS.Torus.WilsonFree.Layers
