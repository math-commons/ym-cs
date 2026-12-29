import LadderMass
/-!
# Every omitted weight has a uniform decrement depending only on the rank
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

def loss (r : ℕ) : ℝ := 1-1/(2*((r:ℝ)+1))

lemma loss_ge (r : ℕ) : 1/4 ≤ loss r := by
  have q := one_div_le_one_div_of_le (show (0:ℝ) < 2 by norm_num)
    (show (2:ℝ) ≤ 2*((r:ℝ)+1) by linarith [Nat.cast_nonneg (α:=ℝ) r])
  unfold loss
  linarith

lemma loss_nn (r : ℕ) : 0 ≤ loss r := le_trans (by norm_num) (loss_ge r)

lemma loss_small (r : ℕ) : loss r < 1 := sub_lt_self _ (by positivity)

theorem after_rank {w : ℕ → ℝ} (h : UnitList w) (v : Exterior.mass w ≤ r + 1/2)
    (p : r ≤ i) : w i ≤ loss r := by
  have g : ((r:ℝ)+1)*w i ≤ r + 1/2 := by
    have z := (h.sum.sum_le_tsum (range (r+1)) fun i _ => h.nn i).trans v
    have a : ∑ _j ∈ range (r+1), w i ≤ ∑ j ∈ range (r+1), w j :=
      sum_le_sum fun j y => h.order ((Nat.lt_succ_iff.mp (mem_range.mp y)).trans p)
    simpa using a.trans z
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)+1 by positivity)
  exact g.trans_eq (by unfold loss; field_simp; ring)

theorem half (r : ℕ) : loss r ^ (2*(r+1)) ≤ 1/2 := by
  have h := pow_le_pow_left₀ (loss_nn r)
    (Real.one_sub_le_exp_neg (1/(2*((r:ℝ)+1)))) (2*(r+1))
  refine le_trans h ?_
  rw [← Real.exp_nat_mul]
  push_cast
  rw [show 2*((r:ℝ)+1)* -(1/(2*(r+1))) = -1 by field_simp,exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 1])

#print axioms loss_ge
#print axioms loss_small
#print axioms after_rank
#print axioms half
end YMCS.Marked.FiniteLevel.Ladder
