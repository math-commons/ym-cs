import GaugeRows
/-!
# Pointwise control of the gauge potential from the axial tree
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open Cells Schur.Estimate LatticePaths Prediction
open YMCS.Ward.Path YMCS.HighForm.Series
variable {M : Shape} {l : ℕ+} {r c β τ : ℝ} {A : Field (fine l M) → ℝ}
    {B : Branch l M β τ A} {P : Potential l M} {S : EdgeRows l M}
    (hr : 0 ≤ r) (q : Representative B P S r c)

lemma depth_limit (x : Site (fine l M)) : (tree l M x).length ≤ 3*l.val := by
  simp only [tree,Cells.ordered,axisWord,List.length_append,List.length_replicate,
    Pi.zero_apply,Nat.sub_zero,Nat.zero_sub,Nat.add_zero]
  have a := Nat.mod_lt (x 0).val l.pos
  have b := Nat.mod_lt (x 1).val l.pos
  have d := Nat.mod_lt (x 2).val l.pos
  omega

include hr q in
lemma row_test (i : Edge l M) (k : Axis) (u : Row M) :
    |pairing (S i k) u| ≤ c * ‖u‖ := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (q.row i k) (norm_nonneg _)))
  rw [mass,sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp
    (mul_nonneg hr dist_nonneg))) (norm_le_pi_norm u j) (abs_nonneg _) (by positivity)

include hr q in
theorem potential_test (k : Axis) (u : Row M) (x : Site (fine l M)) :
    |pairing (P x k) u| ≤ (3*l.val:ℝ) * (c * ‖u‖) := by
  have t : 0 ≤ c := (mass_pos l r x (S (x,0) k)).trans (q.row (x,0) k)
  have a : ∀ y : Site (fine l M), |pairing (P y k) u| ≤
      ((tree l M y).length:ℝ) * (c * ‖u‖) := by
    apply Slice.depth
    · intro y h
      rw [← corner_of_root h,q.corner]
      simp [pairing,Cells.root]
    intro y d
    rw [on_tree B P S q y k,tree_last,List.length_append,List.length_singleton]
    have e := row_test hr q (Slice.incoming y) k u
    rw [show pairing (P (prev y) k - S (Slice.incoming y) k) u =
      pairing (P (prev y) k) u - pairing (S (Slice.incoming y) k) u by
        simp [pairing,sub_mul,sum_sub_distrib]]
    push_cast
    rw [add_mul,one_mul]
    exact (abs_sub _ _).trans (add_le_add d e)
  exact (a x).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast depth_limit x)
    (by positivity))

#print axioms depth_limit
#print axioms row_test
#print axioms potential_test
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
end
