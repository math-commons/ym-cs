import ObliqueSlice
/-!
# Normal forms on the integer cover
The low time residue determines the spatial correction. Crossing its
upper endpoint subtracts exactly one copy of the translation.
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

def reduce (T X : ℕ+) (m t x : ℤ) : Rect T X :=
  (↑t,↑(x - m*(t/T.val)))

lemma reduced_all (T X : ℕ+) (m : ℤ) (z : Rect T X) :
    reduce T X m z.1.val z.2.val = z := by
  obtain ⟨t,x⟩ := z
  have h : t.val / T.val = 0 := Nat.div_eq_of_lt t.val_lt
  simp only [reduce,← Int.natCast_ediv,h,Nat.cast_zero,mul_zero,sub_zero,
    Int.cast_natCast,ZMod.natCast_zmod_val]

lemma reduced_right (T X : ℕ+) (m t x : ℤ) :
    reduce T X m t (x+1) =
      ((reduce T X m t x).1,(reduce T X m t x).2 + 1) := by
  simp [reduce]
  ring

lemma quotient_next (T : ℕ+) (t : ℤ) :
    (t+1)/(T.val:ℤ) = t/T.val +
      if (t:Z T).val+1 = T.val then 1 else 0 := by
  let b : ℤ := T.val
  have p : 0 < b := by dsimp [b]; exact_mod_cast T.pos
  have h := Int.emod_add_mul_ediv t b
  have v := Int.emod_nonneg t p.ne'
  have u := Int.emod_lt_of_pos t p
  have z : ((t:Z T).val:ℤ) = t % b := ZMod.val_intCast t
  have e : t+1 = t%b + 1 + b*(t/b) := by linarith
  change (t+1)/b = t/b + _
  rw [e,Int.add_mul_ediv_left _ _ p.ne']
  split
  · next a =>
    have g : t%b + 1 = b := by rw [← z,← Nat.cast_succ,Nat.succ_eq_add_one,a]
    rw [g,Int.ediv_self p.ne',add_comm]
  next a =>
    have g : t%b + 1 < b := by
      change (t:Z T).val + 1 ≠ T.val at a
      dsimp only [b] at *
      omega
    rw [Int.ediv_eq_zero_of_lt (by omega) g,zero_add,add_zero]

lemma reduced_up (T X : ℕ+) (m t x : ℤ) :
    reduce T X m (t+1) x =
      ((reduce T X m t x).1+1,next m (reduce T X m t x).1 (reduce T X m t x).2) := by
  simp only [reduce,quotient_next,Int.cast_add,Int.cast_one,next]
  split <;> push_cast <;> ring_nf

end Periods

#print axioms Periods.reduced_all
#print axioms Periods.reduced_right
#print axioms Periods.quotient_next
#print axioms Periods.reduced_up

end FiveBox
end YMCS.Marked.FiniteLevel
