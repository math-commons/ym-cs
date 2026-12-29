import LevelMicroHops
/-!
# The Wilson row price vanishes at the vacuum
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
namespace Micro
open Matrix Colour YMCS.Torus.WilsonFree Forest.WilsonBall
open YMCS.Ward.Path YMCS.LatticePaths YMCS.AbsoluteSeries YMCS.Evaluation YMCS.SpatialCost
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A B C : Matrix ι ι ℂ} {K D r b δ ε t η ρ β : ℝ} {a : ι → ℝ}
  {M : Shape} {U V : Field M} {x y o : Site M} {i j : Axis} {k m n : ℕ}
lemma entry_delta (U : Field M) (x y : State M) :
    ‖dirac U x y - dirac (1:Field M) x y‖ ≤ siteBill * near U x.1 := by
  have v : spins x.2.2 y.2.2 ≤ siteBill := by
    refine le_trans ?_ (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2))
    exact (single_le_sum (s:=univ) (f:=spins x.2.2) (fun _ _ => spins_nn ..) (mem_univ y.2.2)).trans
      (single_le_sum (f:=fun s => ∑ t, spins s t) (fun s _ =>
        sum_nonneg fun t _ => spins_nn s t) (mem_univ x.2.2))
  rw [dirac,dirac,of_apply,of_apply,sub_sub_sub_cancel_left,norm_sub_rev,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right v (near_nn _ _)))
  rw [spins,sum_mul]
  refine sum_le_sum fun i _ => ?_
  unfold Torus.hop
  rw [add_sub_add_comm,← mul_sub,← mul_sub,← star_sub,add_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_star]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (shift_change _ _ _ _ _ _).1 (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (shift_change _ _ _ _ _ _).2 (norm_nonneg _))

#print axioms entry_delta

end Micro

end YMCS.Level.PureGuard
