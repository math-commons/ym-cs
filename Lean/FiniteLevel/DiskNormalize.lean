import DiskSeed
/-!
# Returning from unnormalized exterior sums to the probability score
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

open Five
variable {F : Box}

def upper (r : ℕ) := degree r / exp (-(rate r*(2*degree r)^2))
def target (r : ℕ) := min (1/2) (allowance r 1 1)
def demand (r : ℕ) := max 0 (log (upper r ^ (r+1) / target r))

lemma target_pos (r : ℕ) : 0 < target r := lt_min (by norm_num) (allowance_pos r 1 1)
lemma target_lt (r : ℕ) : target r < 1 :=
  (min_le_left _ _).trans_lt (by norm_num)
lemma demand_nn (r : ℕ) : 0 ≤ demand r := le_max_left _ _

lemma demand_fits (r : ℕ) : upper r ^ (r+1) * exp (-demand r) ≤ target r := by
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm (target r)]
  apply (div_le_iff₀ (target_pos r)).mp
  apply (log_le_iff_le_exp (div_pos (pow_pos
    (div_pos (one_pos.trans_le (degree_one _)) (exp_pos _)) _) (target_pos r))).mp
  exact le_max_right _ _

lemma paid_scale (a : Trace F) (i : x ∈ Set.Icc 1 (2*degree r))
    (j : y ∈ Set.Icc 1 (2*degree r)) :
    ((r+1:ℕ):ℝ) / exp (paid F r 1 x y) ≤ upper r := by
  unfold upper
  rw [← degree_cast]
  exact div_le_div_of_nonneg_left (zero_le_one.trans (degree_one _)) (exp_pos _)
    (exp_le_exp.mpr (paid_floor a _ i j))

theorem paid_result (a : Trace F)
    (q : OneSquare.seed F (r+1) ≤ exp (-required r (demand r)))
    (i : x ∈ Set.Icc 1 (2*degree r)) (j : y ∈ Set.Icc 1 (2*degree r)) :
    score (fun t => F t x y) (r+1) 1 ≤ target r := by
  rw [← paid_score,score_wedge]
  have b := spread a (demand_nn _) q i j
  have h := ((paid_trace a r).lists (zero_lt_one.trans_le i.1) (zero_lt_one.trans_le j.1)).choose_spec
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity) (paid_scale a i j) _) b
    (wedge_nn h one_pos _) (pow_nonneg (div_nonneg (zero_le_one.trans (degree_one _))
      (exp_pos _).le) _)).trans (demand_fits r)

#print axioms target_pos
#print axioms target_lt
#print axioms demand_nn
#print axioms demand_fits
#print axioms paid_scale
#print axioms paid_result

end YMCS.Marked.FiniteLevel.ThinDisk
