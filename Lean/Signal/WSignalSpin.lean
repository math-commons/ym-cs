import WSignalFour
/-!
# Two distinct ordered insertions contract by the SU(2) color metric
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

namespace PairSum
variable {m n : ℕ} (i j : Fin n) (a b : Axis)

lemma generator_trace (a b : Axis) :
    trace (generator a * generator b) / 2 = if a=b then (-1:ℂ) else 0 := by
  by_cases h : a = b
  · rw [if_pos h,h,square]
    norm_num [trace,Fin.sum_univ_two,Color]
  rw [if_neg h]
  fin_cases a <;> fin_cases b <;>
    first | exact False.elim (h rfl) |
      norm_num [show (⟨2,by decide⟩ : Axis) = 2 by rfl,generator,Colour.lie,Vacuum.algebra,
        Ball.unit,trace,mul_apply,Fin.sum_univ_two,
        Ne.symm (show (2:Axis) ≠ 0 by decide),Ne.symm (show (2:Axis) ≠ 1 by decide),
        show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide]

lemma two_trace (u : i ≠ j) :
    (Panel.ordinary n).fn (pinned i (pinned j 1 (generator b)) (generator a)) =
      if a=b then (-1:ℂ) else 0 := by
  change trace (word _) / 2 = _
  rcases lt_or_gt_of_ne u with w|w
  · rw [move_left _ _ _ (fun k h => pinned_off _ _ _ _ (ne_of_lt (lt_of_le_of_lt h w))),
      move_left j 1 (generator b) (fun _ _ => rfl),word_one,mul_one,generator_trace]
  rw [move_right _ _ _ (fun k h => pinned_off _ _ _ _ (ne_of_gt (lt_of_lt_of_le w h))),
    move_left j 1 (generator b) (fun _ _ => rfl),word_one,mul_one,
    Matrix.trace_mul_comm,generator_trace]

#print axioms generator_trace
#print axioms two_trace
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
