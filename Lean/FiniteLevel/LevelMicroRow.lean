import LevelJointStep
/-!
# Determinant comparison with nonuniform row costs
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
def row (A : Matrix ι ι ℂ) (i : ι) := ∑ j, ‖A i j‖

omit [DecidableEq ι] in
lemma row_nn (A : Matrix ι ι ℂ) (i : ι) : 0 ≤ row A i :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem price (A : Matrix ι ι ℂ) : ‖A.det‖ ≤ ∏ i, row A i := by
  let f (g : ι → ι) := ∏ i, ‖A i (g i)‖
  let fn := fun σ : Equiv.Perm ι => (σ : ι → ι)
  have e : Function.Injective fn := fun _ _ g => Equiv.ext (congrFun g)
  calc
    ‖A.det‖ ≤ ∑ σ : Equiv.Perm ι, f (fn σ) := by
      rw [← det_transpose A,det_apply']
      refine (norm_sum_le _ _).trans (sum_le_sum fun σ _ => ?_)
      have z : ‖(↑↑(Equiv.Perm.sign σ):ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with g|g <;> simp [g]
      rw [norm_mul,z,one_mul,norm_prod]
      exact le_rfl
    _ ≤ ∏ i, row A i := by
      unfold row
      rw [← sum_image e.injOn,prod_univ_sum]
      exact sum_le_sum_of_subset_of_nonneg (by intro g _; simp)
        (fun _ _ _ => prod_nonneg fun _ _ => norm_nonneg _)

omit [DecidableEq ι] in
theorem mul_row (A : Matrix ι ι ℂ) (k₀ : ∀ i, row B i ≤ K) (i : ι) :
    row (A * B) i ≤ row A i * K := by
  unfold row
  simp only [Matrix.mul_apply]
  refine (sum_le_sum fun j _ => norm_sum_le (s:=univ) (fun k => A i k * B k j)).trans ?_
  rw [sum_comm,sum_mul]
  refine sum_le_sum fun j _ => ?_
  simp only [norm_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_left (k₀ j) (norm_nonneg _)

#print axioms price
#print axioms mul_row

end Micro

end YMCS.Level.PureGuard
