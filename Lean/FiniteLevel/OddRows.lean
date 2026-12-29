import WilsonGrowth
/-!
# Counting the surviving character rows
An odd pair in one residue modulo four has odd half-sum. One block
of length half the modulus therefore holds at most two surviving rows.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Projection

variable {s j u v k M : ℕ}

lemma same_square (a : Odd s) (p : (j+s*u^2) % 2^k = 0)
    (q : (j+s*v^2) % 2^k = 0) : Nat.ModEq (2^k) (u^2) (v^2) :=
  Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_left.mpr a).pow_left k)
    (Nat.ModEq.add_left_cancel' j (p.trans q.symm))

lemma block_unique (a : Odd u) (b : Odd v) (c : u%4/2 = v%4/2)
    (p : Nat.ModEq (2^(k+1)) (u^2) (v^2)) (q : u / 2^k = v / 2^k)
    (h : u ≤ v) : u = v := by
  by_contra! e
  have pos : 0 < v-u := by omega
  have t := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left h 2)).mp p
  rw [Nat.sq_sub_sq,pow_succ'] at t
  rw [Nat.odd_iff] at a b
  have r : v+u = 2*((v+u)/2) := by omega
  have y : Odd ((v+u)/2) := by rw [Nat.odd_iff]; omega
  rw [r,Nat.mul_assoc] at t
  have d := ((Nat.coprime_two_left.mpr y).pow_left k).dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_left two_pos t)
  have l := Nat.le_of_dvd pos d
  have n : 0 < 2^k := by positivity
  have g := Nat.mod_add_div v (2^k)
  rw [← q] at g
  have z := Nat.mul_div_le u (2^k)
  have i := Nat.mod_lt v n
  omega

def rows (M W s j : ℕ) : Finset ℕ :=
  (range M).filter (fun u => Odd u ∧ (j+s*u^2) % W = 0)

lemma count_blocks (a : Odd s) (d : ℕ) (c : M ≤ d * 2^k) :
    (rows M (2^(k+1)) s j).card ≤ d*2 := by
  let f := fun u : ℕ => (u/2^k,u%4/2)
  have n : 0 < 2^k := by positivity
  have t : (rows M (2^(k+1)) s j).card ≤ ((range d) ×ˢ (range 2)).card := by
    apply card_le_card_of_injOn f
    · intro u h
      simp only [mem_coe,rows,mem_filter,mem_range] at h
      exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul n).mpr
        (h.1.trans_le c)),mem_range.mpr (by unfold f; dsimp; omega)⟩
    intro u hu v hv e
    simp only [mem_coe,rows,mem_filter,mem_range] at hu hv
    have m := same_square a hu.2.2 hv.2.2
    have q : u/2^k = v/2^k := congrArg Prod.fst e
    have p : u%4/2 = v%4/2 := congrArg Prod.snd e
    rcases le_total u v with h|h
    · exact block_unique hu.2.1 hv.2.1 p m q h
    exact (block_unique hv.2.1 hu.2.1 p.symm m.symm q.symm h).symm
  simpa using t

theorem row_count (a : Odd s) (c : 2^k ∣ M) :
    (rows M (2^k) s j).card * 2^k ≤ 4*M := by
  cases k with
  | zero =>
    have t := card_le_card (filter_subset (fun u => Odd u ∧ (j+s*u^2) % 2^0 = 0) (range M))
    rw [card_range] at t
    unfold rows
    simp only [pow_zero,mul_one] at *
    omega
  | succ k =>
    obtain ⟨d,h⟩ := c
    have b : M = (2*d)*2^k := by rw [h,pow_succ]; ring
    have t := count_blocks (j:=j) a (2*d) b.le
    exact (Nat.mul_le_mul_right _ t).trans_eq (by rw [b,pow_succ]; ring)

end Projection

#print axioms Projection.same_square
#print axioms Projection.block_unique
#print axioms Projection.count_blocks
#print axioms Projection.row_count

end FiveBox
end YMCS.Marked.FiniteLevel
