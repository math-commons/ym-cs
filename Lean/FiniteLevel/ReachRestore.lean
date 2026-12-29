import ReachLift
/-!
# Logarithmic cost to recover the score from any shifted exterior sum
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Recenter
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}

open Arc
def loss (r : ℕ) (B : ℝ) := degree r * (log (degree r) + B)

lemma loss_nn (r : ℕ) (a : 0 ≤ B) : 0 ≤ loss r B :=
  mul_nonneg (zero_le_one.trans (degree_one _)) (add_nonneg (log_nonneg (degree_one _)) a)

lemma restore_cost (r : ℕ) (B D : ℝ) :
    (degree r / exp (-B))^(r+1)*exp (-(D+loss r B)) = exp (-D) := by
  have p := one_pos.trans_le (degree_one r)
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [log_mul (by positivity) (by positivity),log_pow,log_div p.ne' (exp_pos _).ne',
    log_exp,log_exp,log_exp,← degree_cast,loss]
  ring

lemma recover_score (w : HeatList f X) (v : -B ≤ f 1)
    (q : |wedge f (r+1) 1| ≤ exp (-(D+loss r B))) :
    OneSquare.score f (r+1) 1 ≤ exp (-D) := by
  rw [score_wedge,← restore_cost r B D,← degree_cast]
  have y := zero_le_one.trans (degree_one r)
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left y (exp_pos _) (exp_le_exp.mpr v)) _)
    ((le_abs_self _).trans q) (wedge_nn w one_pos _) (by positivity)

lemma enter (w : HeatList f X) (v : f 1 ≤ 0) :
    |wedge f (r+1) 1| ≤ OneSquare.score f (r+1) 1 := by
  have b : exp (f 1) / ((r+1:ℕ):ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact (exp_le_one_iff.mpr v).trans (by push_cast; linarith)
  rw [abs_of_nonneg (wedge_nn w one_pos _),score_recover (Nat.succ_pos r)]
  exact mul_le_of_le_one_right (score_nn w one_pos _) (pow_le_one₀ (by positivity) b)

def target (r : ℕ) := degree r * log 128

lemma target_nn (r : ℕ) : 0 ≤ target r :=
  mul_nonneg (zero_le_one.trans (degree_one _)) (log_nonneg (by norm_num))

lemma target_eq (r : ℕ) : exp (-target r) = (1/128:ℝ)^(r+1) := by
  rw [target,degree_cast,exp_neg,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 128),div_pow,
    one_pow,one_div]

#print axioms loss_nn
#print axioms restore_cost
#print axioms recover_score
#print axioms enter
#print axioms target_eq
end YMCS.Marked.FiniteLevel.ThinDisk.Recenter
