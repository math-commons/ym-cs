import WSignalDepend
/-!
# Finite terminal rank forces some translated trial to be detected
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace

namespace Signal
variable {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (v : ι → E)


variable [DecidableEq ι]

lemma disparity (d : Module.finrank ℝ E < Fintype.card ι)
    (f : ι → E →ₗ[ℝ] ℝ) (S : ℝ) :
    ∃ j i, |S| ≤ (Fintype.card ι:ℝ) * |(if j=i then S else 0) - f j (v i)| := by
  obtain ⟨j,a,u,b,e⟩ := lost_direction v d
  let r (i : ι) := (if j=i then S else 0) - f j (v i)
  obtain ⟨i,_,h⟩ := exists_max_image univ (fun i => |r i|) ⟨j,mem_univ _⟩
  have c : ∑ i, a i * r i = S := by
    have l := congrArg (f j) e
    simp only [map_sum,map_smul,smul_eq_mul,map_zero] at l
    simp [r,mul_sub,mul_ite,sum_sub_distrib,l,u]
  refine ⟨j,i,?_⟩
  calc
    |S| = |∑ i, a i * r i| := congrArg abs c.symm
    _ ≤ ∑ i, |r i| := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (b i))
    _ ≤ ∑ _ : ι, |r i| := sum_le_sum h
    _ = (Fintype.card ι:ℝ) * |r i| := by simp

#print axioms disparity
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
