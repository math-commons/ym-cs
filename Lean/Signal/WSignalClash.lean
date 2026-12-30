import WSignalFour
/-!
# A shared physical slot kills the double exchange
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
open Rod (footprint)
variable {m n : ℕ} {d : ℕ+}
    (g : Fin m ≃ Fin (4*n) × Fin d.val)
    (p : Panel.Rule n)
    (U : Finset (Fin m))
    (i j k r : Fin n) (X Y Z T : Block)

lemma clash (x y : ℝ) (b : ¬ Disjoint ({i,j} : Finset (Fin n)) {k,r}) :
    Panel.decode p (Panel.factor d) (Panel.labels g) 1
      (cross (Panel.labels g) i j x * cross (Panel.labels g) k r y) = 0 := by
  rw [empty_read,Rod.node_sum]
  apply sum_eq_zero
  intro V _
  by_cases z : entry (Square.key V) (cross (Panel.labels g) i j x) = 0
  · exact mul_eq_zero_of_left z _
  refine mul_eq_zero_of_right _ ?_
  rw [empty_union,← mul_one (cross _ k r y)]
  exact Rod.conflict _ _ _ _ _ _ (cross_body _ _ _ _) (by rwa [cross_body _ _ _ _ _ z])

#print axioms clash
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
