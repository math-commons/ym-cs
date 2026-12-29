import LevelMicroRow
/-!
# Two-sided determinant bounds close to the identity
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
lemma add_one (A : Matrix ι ι ℂ) (i : ι) : row (1 + A) i ≤ 1 + row A i := by
  unfold row
  simp only [Matrix.add_apply]
  refine (sum_le_sum fun j _ => norm_add_le ((1:Matrix ι ι ℂ) i j) (A i j)).trans ?_
  rw [sum_add_distrib]
  simp [Matrix.one_apply,apply_ite norm]

theorem roof (A : Matrix ι ι ℂ) : ‖(1+A).det‖ ≤ exp (∑ i, row A i) := by
  rw [Real.exp_sum]
  exact (price _).trans (prod_le_prod (fun i _ => row_nn _ _) fun i _ =>
    (add_one A i).trans ((add_comm _ _).trans_le (Real.add_one_le_exp _)))

lemma small_inv (small : ∀ i, row A i ≤ 1/2) (e : (1+A)*B = 1) :
    ∀ i, row B i ≤ 2 := by
  intro i
  obtain ⟨j,_,hj⟩ := exists_max_image univ (row B) ⟨i,mem_univ i⟩
  have m := (mul_row A (fun s => hj s (mem_univ s)) j).trans
    (mul_le_mul_of_nonneg_right (small j) (row_nn B j))
  have g := add_one (-(A*B)) j
  rw [add_mul,one_mul] at e
  have eq : 1 + -(A*B) = B := by rw [← e,add_neg_cancel_right]
  have n : row (-(A*B)) j = row (A*B) j := by simp [row]
  rw [eq,n] at g
  exact (hj i (mem_univ _)).trans (by linarith only [m,g])

theorem floor (small : ∀ i, row A i ≤ 1/2) (e : (1+A)*B = 1) :
    1 ≤ ‖(1+A).det‖ * exp (2 * ∑ i, row A i) := by
  have q := small_inv small e
  have r := congrArg (fun X => ‖Matrix.det X‖) e
  simp only [det_mul,norm_mul,det_one,norm_one] at r
  rw [← r]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [add_mul,one_mul] at e
  have eq : 1 + -(A*B) = B := by rw [← e,add_neg_cancel_right]
  refine (show ‖B.det‖ ≤ exp (∑ i, row (-(A*B)) i) by simpa only [eq] using roof (-(A*B))).trans ?_
  rw [exp_le_exp,mul_sum]
  refine sum_le_sum fun i _ => ?_
  simpa only [row,Matrix.neg_apply,norm_neg,mul_comm] using mul_row A q i

#print axioms roof
#print axioms floor

end Micro

end YMCS.Level.PureGuard
