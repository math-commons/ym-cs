import LadderProject
/-!
# Inverse purity bounds the ground-normalized sum and converts the odd sector estimate
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Ladder
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox FiveBox.CapSignal
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}

lemma at_one (B : Schedule) (l j x y : ℕ) :
    primed (B.logs l j) (1,x,y) =
      B.peak l j 1 x y * Exterior.mass (B.weights l j 1 x y) := by
  have w := Schedule.trace_scaled one_pos one_pos B l j x y
  simpa only [one_mul,pow_one,moments,Exterior.mass] using w

lemma Narrow.mass (w : Narrow (B.logs l j) r x y) :
    Exterior.mass (B.weights l j 1 x y) ≤ r + 1/2 := by
  have h := B.unit l j one_pos x y
  have p := B.peak_pos l j 1 x y
  have y₂ := Schedule.trace_scaled one_pos two_pos B l j x y
  rw [mul_one] at y₂
  rw [Narrow,at_one,y₂,mul_pow] at w
  have z : Exterior.mass (B.weights l j 1 x y) ^ 2 ≤ ((r:ℝ)+1/2) *
      moments (B.weights l j 1 x y) 2 := by
    apply le_of_mul_le_mul_left _ (pow_pos p 2)
    exact w.trans_eq (by ring)
  have b := z.trans (mul_le_mul_of_nonneg_left (moments_upper h two_pos) (by positivity))
  rw [sq] at b
  exact le_of_mul_le_mul_right b (one_pos.trans_le (mass_one h))

theorem odd_bound (S : System B l j) (h : Q = 2^n*2^n) (e : Even Q) (v : 0 < a)
    (z : 2 ≤ y) (k : Balance (B.logs l j) Q a y) (w : i ∈ S.modes (a*Q) y)
    (p : Narrow (B.logs l j) r (a*Q) y) (o : 128*((r:ℝ)+1) ≤ 2^n) :
    B.weights l j 1 (a*Q) y i ≤ 1/4 := by
  have M := B.peak_pos l j 1 (a*Q) y
  have q := B.scale_eq l j 1 (a*Q) y i
  rw [pow_one] at q
  have t := project S h e v z k w
  rw [at_one,q] at t
  have g : (2:ℝ)^n * B.weights l j 1 (a*Q) y i ≤
      32 * Exterior.mass (B.weights l j 1 (a*Q) y) := by
    apply le_of_mul_le_mul_left _ M
    linarith only [t]
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^n by positivity)
  linarith only [g,p.mass,o]

#print axioms at_one
#print axioms Narrow.mass
#print axioms odd_bound
end YMCS.Marked.FiniteLevel.Ladder
