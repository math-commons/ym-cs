import LoopMarkedQuietResolution
/-!
# An isolated generator has zero trace on the constant loop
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
open Matrix
namespace PairSum
open Ink (slot)
open Rod (Piece lives footprint)
variable {m n : ℕ}
variable {r : ℕ} {N M : Shape}


lemma traceless (a : Axis) : trace (generator a) = 0 := by
  fin_cases a <;>
    norm_num [show (⟨2,by decide⟩ : Axis) = 2 by rfl,generator,Colour.lie,Vacuum.algebra,
      Ball.unit,trace,Fin.sum_univ_two,
      Ne.symm (show (2:Axis) ≠ 0 by decide),Ne.symm (show (2:Axis) ≠ 1 by decide),
      show (2:Axis) ≠ 0 by decide, show (2:Axis) ≠ 1 by decide]

lemma isolated_trace (a : Axis) (i : Fin n) :
    (Panel.ordinary n).fn (pinned i 1 (generator a)) = 0 := by
  change trace (word (pinned i 1 (generator a))) / 2 = 0
  rw [move_left i 1 (generator a) (fun _ _ => rfl),word_one,mul_one,traceless,zero_div]

lemma separate_halves (a : Axis) (i : Fin n) (j : Fin m) :
    put (Fin.castAdd m i) (pinned (Fin.natAdd n j) 1 (generator a))
      ((Panel.ordinary n).combine (Panel.ordinary m)) (generator a) = 0 := by
  have z : Function.Injective (Fin.castAdd m : Fin n → Fin (n+m)) :=
    fun i j u => by have k := congrArg Fin.val u; exact Fin.ext k
  change (Panel.ordinary n).fn
    (pinned _ (pinned _ (1:Fin (n+m) → Block) (generator a)) (generator a) ∘ Fin.castAdd m) * _ = 0
  apply mul_eq_zero_of_left
  rw [restrict_pin _ _ _ z,skip_pin _ _ _ (fun r => separated_fin r j)]
  exact isolated_trace a i

#print axioms traceless
#print axioms isolated_trace
#print axioms separate_halves
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

