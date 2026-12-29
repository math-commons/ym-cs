import SkewPeriods
/-!
# Translation by one physical unit on a periodic Wilson row
A physical unit has L sites. The qth power translates by qL sites
and acts as identity on the periodic spatial sections.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Periods
open Lattice Torus.Bridge Chart
variable {X Y T : ℕ+} {m : ℤ}

variable {q L n : ℕ}

def grid (X Y : ℕ+) : Board.Steps (Rect X Y) :=
  ![(Equiv.addRight 1).prodCongr (Equiv.refl _),
    (Equiv.refl _).prodCongr (Equiv.addRight 1)]

def slide (X Y : ℕ+) (L : ℕ) (m : ℤ) : Equiv.Perm (Rect X Y) :=
  (Equiv.addRight (↑(m*L):Z X)).prodCongr (Equiv.refl _)

lemma slide_value (x : Z X) (y : Z Y) :
    slide X Y L m (x,y) = (x + ↑(m*L),y) := rfl

lemma slide_back (x : Z X) (y : Z Y) :
    (slide X Y L m).symm (x,y) = (x - ↑(m*L),y) := by
  apply (slide X Y L m).injective
  rw [Equiv.apply_symm_apply,slide_value,sub_add_cancel]

def drift (X Y : ℕ+) (a : 0 < q) (b : X.val = q*L) : Board.Drift (grid X Y) q where
  pos := a
  map := slide X Y L
  zero := by ext ⟨x,y⟩ <;> simp [slide_value]
  add := by
    intro m k
    ext ⟨x,y⟩ <;> simp [slide_value,add_mul,add_assoc]
  cycle := by
    intro m
    have e : (↑((q:ℤ)*L):Z X) = 0 := by
      rw [← Nat.cast_mul,Int.cast_natCast,← b,ZMod.natCast_self]
    ext ⟨x,y⟩ <;> simp only [slide_value,add_mul,Int.cast_add,e,add_zero]
  moves := by
    rintro m i ⟨x,y⟩
    fin_cases i
    · change (x + 1 + _,y) = (x + _ + 1,y)
      rw [add_right_comm]
    rfl

def clock (e : T.val = n+1) : Fin (n+1) ≃ Z T :=
  (finCongr e.symm).trans (ZMod.finEquiv T.val).toEquiv

lemma clock_val (e : T.val = n+1) (t : Fin (n+1)) : (clock e t).val = t.val := by
  obtain ⟨T,p⟩ := T
  change T = n+1 at e
  subst T
  rfl

lemma clock_next (e : T.val = n+1) (t : Fin (n+1)) :
    clock e (finRotate _ t) = clock e t + 1 := by
  obtain ⟨T,p⟩ := T
  change T = n+1 at e
  subst T
  change ZMod.finEquiv (n+1) (finRotate _ t) = ZMod.finEquiv (n+1) t + 1
  simp

lemma closure (a : 0 < q) (b : X.val = q*L) (e : T.val = n+1)
    (x : Z X) (y : Z Y) (t : Fin (n+1)) :
    (Board.boundary (drift X Y a b) m t).symm (x,y) = (next (m*L) (clock e t) x,y) := by
  rw [Board.boundary,next,clock_val,e]
  simp only [Nat.add_right_cancel_iff]
  by_cases v : t = Fin.last n
  · subst t
    simp only [Fin.val_last,if_true,drift,slide_back]
  simp [v,show t.val ≠ n from fun u => v (Fin.ext u)]

end Periods

#print axioms Periods.slide_value
#print axioms Periods.slide_back
#print axioms Periods.clock_val
#print axioms Periods.clock_next
#print axioms Periods.closure

end FiveBox
end YMCS.Marked.FiniteLevel
