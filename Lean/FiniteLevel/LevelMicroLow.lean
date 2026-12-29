import LevelMicroBound
/-!
# The microscopic modulus floor with a tunable coefficient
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
lemma length_small (sm : ∀ e, op.d (U e) 1 ≤ ε) : length U ≤ Forest.count M * (3*ε) := by
  refine (sum_le_sum fun x _ => sum_le_sum fun i _ => sm (x,i)).trans_eq ?_
  simp [Axis,Forest.count]

lemma nonsingular (w : WilsonFree.Window r K ρ η) (sm : Small η U) : (dirac U).det ≠ 0 := by
  have p := WilsonFree.physical_nz w sm 1
  simpa [determinant] using p

theorem lower (w : Warrant r K) (nz : (dirac U).det ≠ 0)
    (sm : ∀ e, op.d (U e) 1 ≤ ε) (bill : 6 * ε * rowBill * K ≤ 1/2) :
    ‖(dirac (1:Field M)).det‖ ≤ ‖(dirac U).det‖ * exp (48 * ε * rowBill * K * Forest.count M) := by
  obtain ⟨P,h,f⟩ := free_rows w M
  have small (i : State M) : row (dirac U - dirac (1:Field M)) i * K ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right ((row_delta U i).trans (mul_le_mul_of_nonneg_right
      (near_small sm i.1) rowBill_pos.le)) w.bound.le).trans bill
  refine (relative_lower h f nz small).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr ?_) (norm_nonneg _))
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    ((row_sum U).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (length_small sm) (by norm_num)) rowBill_pos.le)) w.bound.le)
        (by norm_num : (0:ℝ) ≤ 2)) ?_
  exact le_of_eq (by ring)

#print axioms lower

end Micro

end YMCS.Level.PureGuard
