import LevelMicroNear
/-!
# Factoring by a fixed reference inverse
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
lemma relative (e : C*B = 1) (A : Matrix ι ι ℂ) :
    ‖A.det‖ = ‖B.det‖ * ‖(1+(A-B)*C).det‖ := by
  have q : B*C = 1 := mul_eq_one_comm.mp e
  rw [sub_mul,q,add_sub_cancel,mul_comm ‖B.det‖,← norm_mul,← det_mul,mul_assoc,e,mul_one]

theorem relative_upper (e : C*B = 1) (p : ∀ i, row C i ≤ K)
    (A : Matrix ι ι ℂ) :
    ‖A.det‖ ≤ ‖B.det‖ * exp ((∑ i, row (A-B) i)*K) := by
  rw [relative e A,sum_mul]
  refine mul_le_mul_of_nonneg_left ((roof _).trans (exp_le_exp.mpr ?_)) (norm_nonneg _)
  exact sum_le_sum fun i _ => mul_row _ p i

theorem relative_lower (e : C*B = 1) (p : ∀ i, row C i ≤ K)
    (nz : A.det ≠ 0) (sm : ∀ i, row (A-B) i * K ≤ 1/2) :
    ‖B.det‖ ≤ ‖A.det‖ * exp (2 * ((∑ i, row (A-B) i)*K)) := by
  let T := (A-B)*C
  have q : ‖A.det‖ = ‖B.det‖ * ‖(1+T).det‖ := relative e _
  have ne : (1+T).det ≠ 0 := fun y =>
    (norm_ne_zero_iff.mpr nz) (by rw [q,y,norm_zero,mul_zero])
  have r := floor (A:=T) (fun i => (mul_row _ p i).trans (sm i))
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ne))
  have h : ∑ i, row T i ≤ (∑ i, row (A-B) i)*K := by
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_row _ p i
  rw [q,mul_assoc]
  exact le_mul_of_one_le_right (norm_nonneg _) (r.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by norm_num))) (norm_nonneg _)))

#print axioms relative_upper
#print axioms relative_lower

end Micro

end YMCS.Level.PureGuard
