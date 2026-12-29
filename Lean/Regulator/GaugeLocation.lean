import GaugePeriod
set_option autoImplicit false
open Finset Filter Matrix
open scoped Topology Classical Matrix.Norms.L2Operator
namespace YMCS.Torus.GaugeCover
noncomputable section
open Vacuum Vacuum.Forest Vacuum.Slice Vacuum.Slice.Continuation
variable {M : Shape} {k h n : ℕ} {I J : Type} {s t u r δ ε : ℝ}

variable {z c : ℕ}

lemma Base.cast_next (_b : Base h n z) :
    (advance h n z : ZMod n) = z + (width h n z : ZMod n) := by
  unfold advance
  rw [← Nat.cast_add]
  split
  · rename_i e
    rw [e,ZMod.natCast_self,Nat.cast_zero]
  · rfl

/-- In the individual colour c, the offset is measured from the
unshifted origin, even if the patch straddles the periodic seam. -/
structure Loc (h n c : ℕ) (x : ZMod n) where
  z : ℕ
  e : ℕ
  base : Base h n z
  lo : c ≤ e
  hi : e < width h n z + c
  ends : (z : ZMod n) + e = x

variable {x : ZMod n}

def loc [NeZero n] (p : 0 < h) (m : 8*h ≤ n) (c : ℕ) (x : ZMod n) : Loc h n c x := by
  let y := x - (c : ZMod n)
  let g := get_base p m (ZMod.val_lt y)
  let z := g.choose
  obtain ⟨b,a,f⟩ : Base h n z ∧ z ≤ y.val ∧ y.val < z + width h n z := g.choose_spec
  refine ⟨z,y.val-z+c,b,by omega,by omega,?_⟩
  rw [Nat.cast_add,Nat.cast_sub a,ZMod.natCast_zmod_val]
  unfold y
  abel

lemma Loc.in_box (a : Loc h n c x) (p : 0 < h) :
    (x - (c:ZMod n)).val = a.z + (a.e-c) := by
  have v := a.base.bounds p
  have t := a.hi
  have u := a.lo
  conv_lhs => rw [← a.ends]
  rw [add_sub_assoc,← Nat.cast_sub u,← Nat.cast_add,ZMod.val_natCast_of_lt (by omega)]

lemma Loc.same (a b : Loc h n c x) (p : 0 < h) : a.z = b.z ∧ a.e = b.e := by
  have e := a.in_box p
  have f := b.in_box p
  have l := a.lo
  have u := b.lo
  have i := a.hi
  have j := b.hi
  have q := a.base.unique (w := (x - (c:ZMod n)).val) b.base
    (by omega) (by omega) (by omega) (by omega)
  exact ⟨q,by omega⟩

end
end YMCS.Torus.GaugeCover
