import KernelCharge
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}


lemma half_schur {J : Type} [Fintype J] {W : J → J → ℝ}
    (p : ∀ i j, 0 ≤ W i j) (s : ∀ i j, W i j = W j i)
    (b : ∀ i, (∑ j, W i j) ≤ K) (x : J → ℝ) :
    (∑ i, ∑ j, |x i| * |x j| * W i j) ≤ K * (∑ i, x i ^ 2) := by
  have a : (∑ i, ∑ j, x i ^ 2 * W i j) ≤ K * ∑ i, x i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum,mul_comm]
    exact mul_le_mul_of_nonneg_right (b i) (sq_nonneg _)
  have c : (∑ i, ∑ j, x j ^ 2 * W i j) ≤ K * ∑ i, x i ^ 2 := by
    rw [sum_comm]
    convert a using 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg _ (s j i)
  suffices (∑ i, ∑ j, |x i| * |x j| * W i j) + (∑ i, ∑ j, |x i| * |x j| * W i j) ≤
      K * (∑ i, x i ^ 2) + K * (∑ i, x i ^ 2) by linarith
  refine le_trans ?_ (add_le_add a c)
  simp only [← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [← add_mul,← add_mul _ _ (W i j)]
  apply mul_le_mul_of_nonneg_right _ (p _ _)
  nlinarith [sq_nonneg (|x i| - |x j|),sq_abs (x i),sq_abs (x j)]

def shellFee (l : ℕ+) (r K : ℝ) := 3 * highShell l r * K

lemma slot_shell (g : 0 < r) (k : 0 ≤ K) (i : Slot l M) :
    ∑ j, weightAt r K i j ≤ shellFee l r K := by
  unfold weightAt
  rw [← sum_mul,Fintype.sum_prod_type,sum_comm]
  apply mul_le_mul_of_nonneg_right _ k
  refine (sum_le_sum (g := fun _ => highShell l r) fun j _ => high_shell g i.1).trans ?_
  simp [Axis]

lemma flat_sq (v : Space2 l M) : (∑ i, flatten v i ^ 2) = ‖v‖^2 := by
  rw [Fintype.sum_prod_type,PiLp.norm_sq_eq_of_L2]
  refine sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp [flatten,Real.norm_eq_abs]

lemma flat_expand (v : Space2 l M) :
    (∑ i : Slot l M, flatten v i • pulse i.1 i.2) = v := by
  rw [Fintype.sum_prod_type,sum_comm]
  exact superpose (flatten v)

end
end YMCS.Torus.Vacuum.Slice.Continuation
