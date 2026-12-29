import DiskNormalize
/-!
# A computed depth replaces the compactness threshold at every positive rank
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

def tolerance (r : ℕ) := exp (-required r (demand r)) / degree r ^ (r+1)
def depth (r : ℕ) := 2 * max 0 (log (degree r / (r.factorial * tolerance r)))

lemma tolerance_pos (r : ℕ) : 0 < tolerance r :=
  div_pos (exp_pos _) (pow_pos (one_pos.trans_le (degree_one _)) _)

lemma depth_nn (r : ℕ) : 0 ≤ depth r :=
  mul_nonneg (by norm_num) (le_max_left _ _)

lemma depth_fits (r : ℕ) : ((r:ℝ)+1)*exp (-depth r/2) ≤ r.factorial * tolerance r := by
  have a : 0 < degree r := one_pos.trans_le (degree_one _)
  have b : 0 < (r.factorial:ℝ)*tolerance r :=
    mul_pos (by positivity) (tolerance_pos _)
  change degree r * exp (-depth r/2) ≤ _
  rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm (_*tolerance r)]
  apply (div_le_iff₀ b).mp
  apply (log_le_iff_le_exp (div_pos a b)).mp
  unfold depth
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact le_max_right _ _

theorem sufficient (o : 0 < r) : OneSquare.Sufficient r (tolerance r) := by
  intro F a u
  rw [tolerance,mul_div_cancel₀ _ (pow_pos (one_pos.trans_le (degree_one r)) _).ne'] at u
  refine eventual_rank a o one_pos ?_
  intro x i y j X w
  simp only [mul_one] at w
  have z := paid_result a u i j
  exact (restore w one_pos (Nat.succ_pos r) (z.trans_lt (target_lt r))).2.trans
    (z.trans (min_le_right _ _))

theorem exact_depth (o : 0 < r) : Thin.Enough r (depth r) := by
  refine ⟨depth_nn _,?_⟩
  intro g m Q L t a q i d b z
  obtain ⟨X,w⟩ := (unpriced q a i).lists two_pos two_pos
  exact (sufficient o).population a q i ⟨X,w,(Thin.cover w d b (depth_nn _) z).trans
    (depth_fits r)⟩

#print axioms tolerance_pos
#print axioms depth_nn
#print axioms depth_fits
#print axioms sufficient
#print axioms exact_depth

end YMCS.Marked.FiniteLevel.ThinDisk
