import LevelMicroSum
/-!
# A uniform row and trace estimate in the link distances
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
theorem row_delta (U : Field M) (x : State M) :
    row (dirac U - dirac (1:Field M)) x ≤ near U x.1 * rowBill := by
  have v := siteBill_pos
  have w := near_nn U x.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (site_shell (by norm_num : (0:ℝ) < 1) x)
      (by positivity : 0 ≤ siteBill*exp 1)) w)
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [Matrix.sub_apply]
  by_cases h : 1 < dist (WilsonFree.site x) (WilsonFree.site y)
  · rw [range_dirac U x y h,range_dirac 1 x y h,sub_zero,norm_zero]
    positivity
  rw [mul_assoc siteBill,← Real.exp_add,mul_comm (near _ _)]
  exact (entry_delta U x y).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right v.le (Real.one_le_exp (by linarith))) w)

theorem row_sum (U : Field M) :
    ∑ x, row (dirac U - dirac (1:Field M)) x ≤ 8 * length U * rowBill := by
  refine (sum_le_sum fun x _ => row_delta U x).trans_eq ?_
  rw [← sum_mul,state_total]

theorem upper (w : Warrant r K) (U : Field M) :
    ‖(dirac U).det‖ ≤ ‖(dirac (1:Field M)).det‖ * exp (8 * length U * rowBill * K) := by
  obtain ⟨P,h,f⟩ := free_rows w M
  exact (relative_upper h f _).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (row_sum U) w.bound.le)) (norm_nonneg _))

#print axioms row_sum
#print axioms upper

end Micro

end YMCS.Level.PureGuard
