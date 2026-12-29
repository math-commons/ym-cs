import RationalWilson
/-!
# One character convention for all Wilson translations
The discrete Fourier factors are fixed by the period. A Bezout coefficient
gives a representative for the changed temporal seam.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Momentum
open Projection
variable {q M W c s u m n : ℕ}

def angle (q : ℕ) (a : ℤ) : ℂ :=
  Complex.exp ((a:ℂ)/(q:ℂ) * (2 * Real.pi * Complex.I))

lemma add (q : ℕ) (a b : ℤ) :
    angle q (a+b) = angle q a * angle q b := by
  rw [angle,angle,angle,Int.cast_add,add_div,add_mul,Complex.exp_add]

lemma norm (q : ℕ) (a : ℤ) : ‖angle q a‖ = 1 := by
  rw [angle,Complex.norm_exp]
  have h : (a:ℂ)/(q:ℂ) = (((a:ℝ)/q : ℝ):ℂ) := by push_cast; rfl
  rw [h]
  simp

lemma primitive (h : 0 < q) (a : ℤ) : angle q a = 1 ↔ (q:ℤ) ∣ a := by
  have v : (2 * (Real.pi:ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  have d : (q:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [angle,Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨i,e⟩
    have t := (div_eq_iff d).mp (mul_right_cancel₀ v e)
    rw [mul_comm] at t
    exact ⟨i,by exact_mod_cast t⟩
  rintro ⟨i,e⟩
  refine ⟨i,?_⟩
  rw [e,Int.cast_mul,Int.cast_natCast,mul_div_cancel_left₀ _ d]

lemma half (h : 0 < q) : angle (2*q) q = -1 := by
  have v : (q:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [angle,Int.cast_natCast,Nat.cast_mul,Nat.cast_ofNat]
  rw [show (q:ℂ)/(2*q)*(2*Real.pi*Complex.I) = Real.pi*Complex.I by field_simp]
  exact Complex.exp_pi_mul_I

lemma scale (p : 0 < c) (q : ℕ) (a : ℤ) : angle (c*q) (c*a) = angle q a := by
  have v : (c:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  simp only [angle,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_div_mul_left _ _ v]

lemma multiple (q : ℕ) (a : ℤ) (s : ℕ) : angle q (s*a) = (angle q a)^s := by
  induction s with
  | zero => simp [angle]
  | succ s ih => rw [Nat.cast_succ,add_mul,one_mul,add,ih,pow_succ]

lemma parity (h : 0 < q) (s : ℕ) :
    angle (2*q) (s*(q:ℤ)) = if Odd s then -1 else 1 := by
  rw [multiple,half h]
  split
  next p => exact p.neg_one_pow
  next p => exact (Nat.not_odd_iff_even.mp p).neg_one_pow

lemma invert (p : q ∣ 2^n) (a : Odd u) :
    Int.ModEq (q:ℤ) ((u:ℤ)*Nat.gcdA u q) 1 := by
  have k : Nat.Coprime u q :=
    Nat.Coprime.of_dvd_right p ((Nat.coprime_two_right.mpr a).pow_right n)
  have v := Nat.gcd_eq_gcd_ab u q
  rw [k.gcd_eq_one, Nat.cast_one] at v
  exact Int.modEq_iff_dvd.mpr ⟨Nat.gcdB u q, by linarith only [v]⟩

def canonical (p : M*W ∣ 2^n) : Phase M W where
  χ := angle (M*W)
  add := add _
  norm := norm _
  trivial := by
    intro a
    have h : 0 < M*W := Nat.pos_of_dvd_of_pos p (by positivity)
    rw [primitive h,Nat.cast_mul]
  inv := fun u => Nat.gcdA u (M*W)
  correct := fun _ a => by simpa only [Nat.cast_mul] using invert p a

end Momentum

#print axioms Momentum.add
#print axioms Momentum.norm
#print axioms Momentum.primitive
#print axioms Momentum.half
#print axioms Momentum.scale
#print axioms Momentum.multiple
#print axioms Momentum.parity
#print axioms Momentum.invert
#print axioms Momentum.canonical

end FiveBox
end YMCS.Marked.FiniteLevel
