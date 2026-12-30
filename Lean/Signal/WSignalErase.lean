import WSignalExPrice
/-!
# A dimension-free correction by deleting the touched row and column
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
variable {m n o h : ℕ} {d : ℕ+}
    (g : Fin m ≃ Fin (4*(n+o)) × Fin d.val)
    (R : Fin h → MatrixAt (n+o))
    (w : ∀ i j : Fin (n+o), Choice (twins n o) i j) (ok : Within (n:=n) (o:=o) w)

variable (A : Fin n → Fin o → ℝ)

lemma ordered_error {B : ℝ}
    (u : ∀ i, ∑ r, |A i r| ≤ B) (v : ∀ j, ∑ k, |A k j| ≤ B) :
    |ordered A - volumePair A ^ 2| ≤ (∑ i, ∑ j, |A i j|) * (B+B) := by
  have z (i : Fin n) (j : Fin o) :
      |A i j * fresh A i j - A i j * volumePair A| ≤ |A i j| * (B+B) := by
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((fresh_error A i j).trans (add_le_add (u i) (v j))) (abs_nonneg _)
  conv_lhs =>
    rw [ordered,pow_two]
    enter [1,2,1]
    rw [volumePair]
  simp only [sum_mul,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun i _ => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun j _ => z i j)))

#print axioms ordered_error
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
