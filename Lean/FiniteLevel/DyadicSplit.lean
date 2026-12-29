import CharacterCancellation
/-!
# Decompose the projection before estimating its real part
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
variable {s j u z M W k : ℕ}

variable {n c Q : ℕ} {b : ℝ} {F : ℕ → ℝ}

lemma evens (F : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (2*n), F i =
      (∑ i ∈ range n, F (2*i)) + ∑ u ∈ (range (2*n)).filter Odd, F u := by
  simp only [sum_filter]
  induction n with
  | zero => simp
  | succ n ih =>
    have u : ¬Odd (2*n) := Nat.not_odd_iff_even.mpr (even_two_mul _)
    have y : Odd (2*n+1) := ⟨n,rfl⟩
    rw [show 2*(n+1) = 2*n+1+1 by omega]
    simp only [sum_range_succ,if_neg u,if_pos y,ih]
    ring

def block (F : ℕ → ℝ) (c M W : ℕ) :=
  ∑ u ∈ (range M).filter Odd, ∑ z ∈ range W, F (c*(u+M*z))

lemma blocks (F : ℕ → ℝ) (c W : ℕ) (e : Even M) :
    ∑ x ∈ (range (M*W)).filter Odd, F (c*x) = block F c M W := by
  unfold block
  simp only [sum_filter]
  induction W with
  | zero => simp
  | succ w ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    have ii (p : Prop) [Decidable p] (a b : ℝ) :
        (if p then a+b else 0) = (if p then a else 0) + (if p then b else 0) := by
      split <;> simp
    simp_rw [sum_range_succ,ii,sum_add_distrib]
    apply congrArg (_ + ·)
    refine sum_congr rfl fun x _ => ?_
    have y : Odd (M*w+x) ↔ Odd x := by
      rw [Nat.odd_iff,Nat.odd_iff]
      have h := Nat.even_iff.mp (e.mul_right w)
      omega
    simp only [y]
    rw [add_comm (M*w)]

def Control (F : ℕ → ℝ) (Q : ℕ) (b : ℝ) :=
  ∀ c M k : ℕ, 0 < c → 0 < M → Even M → 2^k ∣ M → c*(M*2^k) = Q →
    block F c M (2^k) ≤ 4*(M:ℝ)*b

lemma by_pairs (a : Control F Q b) (p : 0 < c) (h : c*(2^n*2^n) = Q) :
    ∑ i ∈ range (2^n*2^n), F (c*i) ≤ F 0 + 16*((2:ℝ)^n-1)*b := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    have e : Even ((2:ℕ)^(n+1)) := by rw [pow_succ']; exact even_two_mul _
    have t : 2^(n+1)*2^(n+1) = 2*(2^(n+1)*2^n) := by ring
    have y : 2^(n+1)*2^n = 2*(2^n*2^n) := by ring
    have g := a c _ (n+1) p (by positivity) e dvd_rfl h
    have f := a (c*2) _ n (by positivity) (by positivity) e
      (pow_dvd_pow 2 (by omega)) (by rw [mul_assoc,← t,h])
    have v := ih (c:=c*2*2) (by positivity) (by rw [mul_assoc,← y,mul_assoc,← t,h])
    have split (m w d : ℕ) (x : m*2^w = 2*d) (u : Even m) (z : ℕ) :
        ∑ i ∈ range (m*2^w), F (z*i) =
        (∑ i ∈ range d, F (z*2*i)) + block F z m (2^w) := by
      rw [← blocks F z _ u,x,evens]
      simp only [mul_assoc]
    rw [split _ _ _ t e,split _ _ _ y e]
    push_cast at g f
    simp only [pow_succ (2:ℝ) n] at g f ⊢
    linarith only [v,g,f]

end Projection

#print axioms Projection.evens
#print axioms Projection.blocks
#print axioms Projection.by_pairs

end FiveBox
end YMCS.Marked.FiniteLevel
