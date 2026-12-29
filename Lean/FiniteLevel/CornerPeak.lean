import CornerBounds
/-!
# A long side bounds the loss in converting to ground units
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Corner
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox FiveBox.CapSignal
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
open Torus.ShortTrace (Padded)
open Ladder
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}

lemma top_powers (h : Padded Z w) (m : ℕ) :
    Z (m+1) ≤ w 0 ^ m * Z 1 := by
  refine hasSum_le (fun i => ?_) (h.2.2 _ (Nat.succ_pos m))
    ((Stress.padded_linear h).mul_left _)
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (h.1 i) (h.2.1 (Nat.zero_le i)) _) (h.1 i)

lemma top_cost (h : Padded Z w) (v : 1 ≤ Z L) (p : 0 < L) :
    ((L:ℝ)-1)*(1-w 0) + 1 ≤ Z 1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have t := v.trans (top_powers h m)
  have a : w 0 ≤ exp (w 0 - 1) := by linarith only [Real.add_one_le_exp (w 0 - 1)]
  have z := (pow_le_pow_left₀ (h.1 _) a m)
  have g : 0 ≤ Z 1 := (tsum_nonneg h.1).trans_eq (Stress.padded_linear h).tsum_eq
  have b := t.trans (mul_le_mul_of_nonneg_right z g)
  rw [← Real.exp_nat_mul,show (m:ℝ)*(w 0-1) = -(m*(1-w 0)) by ring,exp_neg,
    inv_mul_eq_div,le_div_iff₀ (exp_pos _),one_mul] at b
  rw [Nat.cast_succ,add_sub_cancel_right]
  exact (Real.add_one_le_exp _).trans b

theorem convert (h : Padded Z w) (v : 1 ≤ Z L) (p : 4*(r+1)^2 ≤ L)
    (a : Z 1 ≤ r + 1/4) :
    (r:ℝ)+1/4 ≤ (r+1/2)*w 0 := by
  have l : 0 < L := lt_of_lt_of_le (by positivity) p
  have g : 4*((r:ℝ)+1)^2 ≤ L := by exact_mod_cast p
  have z := (top_cost h v l).trans a
  have e : (r:ℝ)+1/2 < (L:ℝ)-1 := by
    nlinarith only [g,Nat.cast_nonneg (α:=ℝ) r]
  apply le_of_mul_le_mul_left _ (show 0 < (L:ℝ)-1 by linarith only [e,Nat.cast_nonneg (α:=ℝ) r])
  nlinarith only [mul_le_mul_of_nonneg_left z (show (0:ℝ) ≤ r+1/2 by positivity),g,
    Nat.cast_nonneg (α:=ℝ) r]

#print axioms top_powers
#print axioms top_cost
#print axioms convert
end YMCS.Marked.FiniteLevel.Corner
