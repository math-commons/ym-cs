import WSignalOrdered
/-!
# Deleted row and column in the ordered contraction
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

def volumePair := ∑ k, ∑ r, A k r

lemma fresh_error (i : Fin n) (j : Fin o) :
    |fresh A i j - volumePair A| ≤ (∑ r, |A i r|) + ∑ k, |A k j| := by
  have u (k : Fin n) (r : Fin o) :
      |(if i ≠ k ∧ j ≠ r then A k r else 0) - A k r| ≤
      (if i = k then |A i r| else 0) + (if j = r then |A k j| else 0) := by
    by_cases x : i = k <;> by_cases y : j = r <;> simp [x,y]
  rw [fresh,volumePair,← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  have z := (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (s:=univ) fun k _ => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (s:=univ) fun r _ => u k r))
  simpa [sum_add_distrib,Finset.sum_ite_irrel] using z

#print axioms fresh_error
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
