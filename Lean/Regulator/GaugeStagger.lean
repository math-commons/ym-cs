import GaugeLocation
set_option autoImplicit false
open Finset Filter Matrix
open scoped Topology Classical Matrix.Norms.L2Operator
namespace YMCS.Torus.GaugeCover
noncomputable section
open Vacuum Vacuum.Forest Vacuum.Slice Vacuum.Slice.Continuation
variable {M : Shape} {k h n : ℕ} {I J : Type} {s t u r δ ε : ℝ}

variable {j c : ℕ} {x : ZMod n}

/-- Earlier colours can only occupy the same cell or its successor. -/
lemma Loc.compare (a : Loc h n c x) (b : Loc h n j x) (p : 0 < h)
    (i : j ≤ c) (u : c ≤ 6*h) :
    b.z = a.z ∧ b.e = a.e ∨
      b.z = advance h n a.z ∧ width h n a.z + b.e = a.e := by
  have t := a.hi
  have v := a.lo
  by_cases e : a.e < width h n a.z + j
  · exact Or.inl (b.same ⟨a.z,a.e,a.base,by omega,e,a.ends⟩ p)
  have r := a.base.next p
  have l := r.bounds p
  have f : (advance h n a.z : ZMod n) + ↑(a.e-width h n a.z) = x := by
    rw [a.base.cast_next,add_assoc,← Nat.cast_add,Nat.add_sub_of_le (by omega),a.ends]
  have y : b.z = advance h n a.z ∧ b.e = a.e-width h n a.z :=
    b.same ⟨_,_,r,by omega,by omega,f⟩ p
  exact Or.inr ⟨y.1,by omega⟩

lemma Loc.step (a : Loc h n c x) (b : Loc h n c (x+1)) (p : 0 < h) :
    b.z = a.z ∧ b.e = a.e+1 ∨
      b.z = advance h n a.z ∧ b.e = c ∧ a.e+1 = width h n a.z+c := by
  have t := a.hi
  have v := a.lo
  by_cases e : a.e+1 < width h n a.z + c
  · exact Or.inl (b.same ⟨a.z,a.e+1,a.base,by omega,e,
      by rw [Nat.cast_add,Nat.cast_one,← add_assoc,a.ends]⟩ p)
  have r := a.base.next p
  have l := r.bounds p
  have f : (advance h n a.z : ZMod n) + c = x+1 := by
    rw [a.base.cast_next,add_assoc,← Nat.cast_add,
      show width h n a.z + c = a.e + 1 by omega,Nat.cast_add,Nat.cast_one,
      ← add_assoc,a.ends]
  have y : b.z = advance h n a.z ∧ b.e = c := b.same ⟨_,_,r,le_rfl,by omega,f⟩ p
  exact Or.inr ⟨y.1,y.2,by omega⟩

end
end YMCS.Torus.GaugeCover
