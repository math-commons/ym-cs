import WSignalPatch
/-!
# A normalized null direction among more trials than terminal variables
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

theorem lost_direction (d : Module.finrank ℝ E < Fintype.card ι) :
    ∃ (j : ι) (a : ι → ℝ), a j = 1 ∧ (∀ i, |a i| ≤ 1) ∧ ∑ i, a i • v i = 0 := by
  have dep : ¬ LinearIndependent ℝ v := fun h => d.not_ge h.fintype_card_le_finrank
  obtain ⟨b,p,i,q⟩ := Fintype.not_linearIndependent_iff.mp dep
  obtain ⟨j,_,u⟩ := exists_max_image univ (fun i => |b i|) ⟨i,mem_univ _⟩
  have x := (abs_pos.mpr q).trans_le (u i (mem_univ _))
  refine ⟨j,fun i => (b j)⁻¹ * b i,inv_mul_cancel₀ (abs_pos.mp x),fun i => ?_,?_⟩
  · rw [abs_mul,abs_inv,inv_mul_le_iff₀ x,mul_one]
    exact u i (mem_univ _)
  simp_rw [mul_smul,← Finset.smul_sum,p,smul_zero]

#print axioms lost_direction
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
