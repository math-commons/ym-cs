import LadderLoss
/-!
# A quadratic cooling time pays the full translated trace budget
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

lemma bits (r : ℕ) :
    startAt r ^ timeAt r = (1/2:ℝ)^(672*(r+1)) := by
  rw [seed_exact,one_div,← inv_pow,← pow_mul,timeAt,
    show 21*(32*(r+1)) = 672*(r+1) by ring,one_div]

lemma pay (r : ℕ) : ((r:ℝ)+1/2) * (1/2:ℝ)^(673*(r+1)) ≤ bound r 0 := by
  have k : ((r:ℝ)+1/2) ≤ 2^(r+1) :=
    le_trans (b:=(r:ℝ)+1) (by linarith)
      (by exact_mod_cast (Nat.lt_two_pow_self (n:=r+1)).le)
  rw [bound,bits,show 673*(r+1) = r+1 + 672*(r+1) by ring,pow_add,← mul_assoc]
  apply mul_le_of_le_one_left (by positivity)
  rwa [show (1/2:ℝ)^(r+1) = ((2:ℝ)^(r+1))⁻¹ by rw [one_div,inv_pow],← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]

lemma cooled (g : (128*(r+1))^2 ≤ Q) :
    ((r:ℝ)+1/2) * loss r ^ (Q-1) ≤ bound r 0 := by
  apply le_trans _ (pay r)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have a : 2*(r+1)*(673*(r+1)) ≤ Q-1 := by
    have h : 2*(r+1)*(673*(r+1)) + 1 ≤ (128*(r+1))^2 := by nlinarith
    exact Nat.le_sub_one_of_lt (h.trans g)
  refine (pow_le_pow_of_le_one (loss_nn r) (loss_small r).le a).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (loss_nn r) _) (half r) _

theorem reach (h : Q = 2^n*2^n) (o : 128*(r+1) ≤ 2^n) :
    (128*(r+1))^2 ≤ Q := by rw [sq,h]; exact Nat.mul_le_mul o o

#print axioms bits
#print axioms pay
#print axioms cooled
#print axioms reach
end YMCS.Marked.FiniteLevel.Ladder
