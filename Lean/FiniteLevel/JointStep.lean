import ReachHybrid
/-!
# A single factor of a jointly cooled selection
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Collective
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}

variable {S : ℝ}
open Recenter Arc
lemma gain (a : 0 ≤ x) (b : 1 ≤ s) : x^s ≤ exp (-(s-1)*(1-x)) * x := by
  rcases a.eq_or_lt with h|h
  · rw [← h,zero_rpow (one_pos.trans_le b).ne',mul_zero]
  have e := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos h) (sub_nonneg.mpr b)
  rw [rpow_def_of_pos h]
  conv_rhs =>
    rhs
    rw [← exp_log h]
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith)

def factor (s p t : ℝ) := exp (-(s-1)*(p-t))

lemma erase_factor (w : ℕ → ℝ) (a : ∀ i, 0 ≤ w i) (b : 1 ≤ s)
    (S : Finset ℕ) (i : ℕ) (v : i ∈ S) (p : ℕ) :
    w i ^ s * factor s p (∑ j ∈ S.erase i, w j) ≤
      factor s (p+1) (∑ j ∈ S, w j) * w i := by
  unfold factor
  refine (mul_le_mul_of_nonneg_right (gain (a i) b) (exp_pos _).le).trans_eq ?_
  rw [mul_right_comm,← exp_add,← add_sum_erase S w v]
  ring_nf

#print axioms gain
#print axioms erase_factor
end YMCS.Marked.FiniteLevel.ThinDisk.Collective
