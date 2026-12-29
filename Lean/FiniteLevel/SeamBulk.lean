import FiniteSeams
/-!
# The volume term commutes with every change of cut
A polynomial integral may always be used in its original normalization.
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
open ShortTrace
variable {W : Shifts} {A : Sectors}

def factor (P : ℝ) (t x y : ℕ) := exp (-(P * (t*x*y : ℝ)))

def remove (P : ℝ) (W : Shifts) : Shifts :=
  fun t x y m => (factor P t x y:ℂ) * W t x y m

lemma growth (P : ℝ) (t x y : ℕ) :
    factor P t x y = (exp (-P * x * y))^t := by
  rw [factor,← exp_nat_mul]
  congr 1
  ring

lemma multiply {f : ℕ → ℝ} (h : PositiveSum f) (a : ℝ) :
    PositiveSum (fun n => exp a ^ n * f n) := by
  obtain ⟨I,g,w,b,e⟩ := h
  refine ⟨I,g,fun i => exp a * w i,fun i => mul_nonneg (exp_pos _).le (b i),?_⟩
  intro n u
  dsimp only
  rw [e n u,mul_sum]
  exact sum_congr rfl (fun i _ => (mul_pow _ _ _).symm)

lemma Realizes.remove_bulk (h : Realizes W A) (P : ℝ) :
    ∃ V, Realizes (remove P W) V := by
  refine ⟨fun x y s t => exp (-P*x*y)^t * A x y s t,?_,?_⟩
  · intro x y p q e s
    exact multiply (h.pieces x y p q e s) _
  intro t x y p q r e m
  rw [remove,h.read t x y p q r e,growth,wave,wave,mul_sum]
  exact sum_congr rfl fun s _ => by simp only [Complex.ofReal_mul,mul_assoc]

lemma Exact.remove_bulk (g : Exact W) (P : ℝ) : Exact (remove P W) := by
  constructor
  · intro t x y p q r
    rw [remove,remove,g.half _ _ _ p q r]
    have h : factor P t (2*x) y = factor P x (2*t) y := by
      simp only [factor,Nat.cast_mul,Nat.cast_ofNat]
      ring_nf
    rw [h]
  · intro t x p q
    have e : (fun y => (remove P W t (2*x) y x).re) =
        fun y => exp (-P*t*(↑(2*x:ℕ):ℝ)) ^ y * (W t (2*x) y x).re := by
      funext y
      simp only [remove,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,factor,← exp_nat_mul]
      congr 2
      ring
    rw [e]
    exact multiply (g.third t x p q) _
  intro c d y u a b v s i z m o
  rw [remove,remove,g.recut c d y u a b v s i z m o]
  simp only [factor,Nat.cast_one,one_mul,Nat.cast_mul]

end Momentum

#print axioms Momentum.growth
#print axioms Momentum.multiply
#print axioms Momentum.Realizes.remove_bulk
#print axioms Momentum.Exact.remove_bulk

end FiveBox
end YMCS.Marked.FiniteLevel
