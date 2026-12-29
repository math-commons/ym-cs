import LinkRestriction
/-!
# One-dimensional folding through sites acts on adjacent pairs as on bonds
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

namespace Row
variable {m : ℕ} [NeZero m] {h : ℕ}
abbrev R (m : ℕ) := ZMod m

def phi (h : ℕ) (b : Bool) (z x : R m) :=
  if (x-z).val + b.toNat ≤ h then x else z+z-x-b.toNat

omit [NeZero m] in
lemma forward (l : m = h + h) (z : R m) {j : ℕ} (a : j < h) :
    phi h true z (z+(j:ℕ)) = z+j := by
  simp [phi,ZMod.val_natCast_of_lt (show j < m by omega),a]

lemma reverse (l : m = h + h) (z : R m) :
    phi h true z (z-1) = z := by
  have p : (z-1-z).val = m-1 := by
    rw [sub_right_comm,sub_self,zero_sub]
    cases m with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => exact ZMod.val_neg_one n
  rw [phi,if_neg (by have := NeZero.ne m; simp only [p,Bool.toNat_true]; omega)]
  simp only [Bool.toNat_true,Nat.cast_one]
  abel

lemma back (l : m = h + h) (z x : R m) :
    (phi h true z x - z).val < h := by
  unfold phi
  simp only [Bool.toNat_true,Nat.cast_one]
  split
  · omega
  · have q := ZMod.val_lt (x-z)
    have e : z+z-x-1-z = (↑(m-((x-z).val+1)) : R m) := by
      rw [Nat.cast_sub (by omega),ZMod.natCast_self,Nat.cast_add,
        ZMod.natCast_zmod_val,Nat.cast_one]
      abel
    rw [e,ZMod.val_natCast_of_lt (by omega)]
    omega

lemma pair (l : m = h + h) (z x : R m) :
    (phi h false z x = phi h true z x ∧
      phi h false z (x+1) = phi h true z x + 1) ∨
    (phi h false z x = phi h true z x + 1 ∧
      phi h false z (x+1) = phi h true z x) := by
  have a := ZMod.val_lt (x-z)
  have t : (x+1-z).val = ((x-z).val+1)%m := by
    rw [show x+1-z = x-z+1 by abel,← ZMod.natCast_zmod_val (x-z),← Nat.cast_add_one,
      ZMod.val_natCast,ZMod.natCast_zmod_val]
  simp only [phi,Bool.toNat_false,Bool.toNat_true,Nat.cast_zero,Nat.cast_one,
    Nat.add_zero,sub_zero,t]
  by_cases u : (x-z).val+1 < m
  · rw [Nat.mod_eq_of_lt u]
    by_cases g : (x-z).val+1 ≤ h
    · left; simp [g,show (x-z).val ≤ h by omega]
    right
    rw [if_neg g]
    constructor
    · split
      · have w : x-z = (h:R m) := by
          rw [← ZMod.natCast_zmod_val (x-z),show (x-z).val = h by omega]
        have r : (h:R m)+h = 0 := by rw [← Nat.cast_add,← l,ZMod.natCast_self]
        rw [show x = (h:R m)+z by exact sub_eq_iff_eq_add.mp w]
        linear_combination r
      · abel
    · rw [if_neg g]
      abel
  · have y : x-z+1 = 0 := by
      rw [← ZMod.natCast_zmod_val (x-z),← Nat.cast_add_one,
        show (x-z).val+1 = m by omega,ZMod.natCast_self]
    have q : x+1 = z := by rw [← sub_eq_zero,show x+1-z=x-z+1 by abel,y]
    have v := NeZero.ne m
    rw [show (x-z).val+1 = m by omega,Nat.mod_self,if_neg (by omega : ¬ m ≤ h),if_pos (Nat.zero_le _)]
    right
    have eh : (z+z-x-1) = z := by linear_combination -q
    rw [eh,q]
    split
    · have : h = 1 := by omega
      subst h
      have r : (1:R m)+1 = 0 := by
        simpa only [l, Nat.cast_add,Nat.cast_one] using (ZMod.natCast_self m)
      constructor
      · linear_combination q - r
      · rfl
    · constructor
      · linear_combination -q
      · rfl

end Row

end SiteCut

#print axioms SiteCut.Row.forward
#print axioms SiteCut.Row.reverse
#print axioms SiteCut.Row.back
#print axioms SiteCut.Row.pair

end FiveBox
end YMCS.Marked.FiniteLevel
