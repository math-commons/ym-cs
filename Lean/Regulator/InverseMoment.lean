import ActualRows
import StationaryRead

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

def inverse := (HighForm.root W.symm).comp (HighForm.root W.symm)

lemma left (x : Space2 l M) : inverse W (W.op x) = x := by
  let R := HighForm.root W.symm
  have s : Function.Surjective R := fun y =>
    ⟨W.op (R y),HighForm.square W.symm W.positive y⟩
  obtain ⟨y,rfl⟩ := s x
  exact congrArg R (HighForm.square W.symm W.positive y)

lemma inverse_moment (p : 0 < α) (a : Moment (anchor l M) (HighForm.root W.symm) α D) :
    Moment (anchor l M) (inverse W) α (D*D) := by
  let R := HighForm.root W.symm
  intro i X u b
  rw [mul_assoc]
  apply a
  intro j
  rw [mul_left_comm]
  apply a
  intro k
  refine (b k).trans ?_
  have e := mul_le_mul_of_nonneg_left (dist_triangle (anchor l M i) (anchor l M j)
    (anchor l M k)) p.le
  have nu := (norm_nonneg _).trans (b i)
  simp at nu
  rw [mul_add,Real.exp_le_exp.symm] at e
  rw [Real.exp_add,mul_comm (Real.exp _)] at e
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right e nu

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
