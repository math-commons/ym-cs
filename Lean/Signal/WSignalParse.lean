import WSignalStock
/-!
# Extraction of the unsettled ordered exchange matrix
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
variable {m n h : ℕ} {d : ℕ+}
    (g : Fin m ≃ Fin (4*n) × Fin d.val)
    (p : Panel.Rule n) (R : Fin h → MatrixAt n)
    (w : ∀ i j : Fin n, Choice p i j)

theorem exchange_unfolded :
    exchangeSeries g p R w = ∑ u, ∑ i, ∑ j,
      if (w i j).claimed then 0 else cross (Panel.labels g) i j (R u i j) := by
  rw [exchangeSeries,unpaidItems,sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [stock,settled,stage,filler,blank_single,ite_self,sum_const_zero,zero_add]
  apply sum_congr rfl
  intro u _
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [not_true_eq_false,if_false,couple,sum_const_zero,zero_add,ite_not]

lemma cross_collect (e : Fin m → Fin n × Color × Color) (i j : Fin n) (y : Fin h → ℝ) :
    ∑ u, cross e i j (y u) = cross e i j (∑ u, y u) := by
  simp_rw [separated,← Finset.sum_smul,Finset.sum_div]

#print axioms exchange_unfolded
#print axioms cross_collect
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
