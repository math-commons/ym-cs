import LoopMarkedPairSumBudget
/-!
# Explicit perimeter factor independent of the terminal filler matrices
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


variable {d : ℕ+} (g : Fin m ≃ Fin (4*n) × Fin d.val)
    (i j : Fin n) (D : Fin n → Block) (y : ℝ)
    (p : Panel.Rule n)
variable {h : ℕ}
    (R : Fin h → MatrixAt n) (w : ∀ i j : Fin n, Choice p i j)

def total (A : MatrixAt n) :=
  (∑ i, A i i) +
    ∑ i, ∑ j, if (w i j).claimed ∧ i ≠ j then A i j else 0

def rate := (3/2:ℝ)*(∑ u, total p w (R u))

lemma stage_rate (u : Fin h) :
    (∑ v, (stage g p R w u v).scalar) = scalar (total p w (R u)) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,total]
  change (∑ i, scalar (R u i i)) + ∑ i, ∑ j, (w i j).amount (R u i j) = _
  have t (i j : Fin n) : (w i j).amount (R u i j) =
      scalar (if (w i j).claimed ∧ i ≠ j then R u i j else 0) := by
    rw [Choice.amount];split <;> simp [scalar]
  simp_rw [t]
  have x (z : ℝ) : scalar z = ((-3:ℂ)/2)*(z:ℂ) := by rw [scalar];push_cast;ring
  simp_rw [x]
  push_cast
  simp only [mul_add,mul_sum]

theorem positive_factor :
    Rod.discount (stock g D p R w) univ = (Real.exp (rate p R w) : ℂ) := by
  rw [Rod.discount,Fintype.sum_sum_type,Fintype.sum_prod_type]
  change Complex.exp (-((∑ _ : Fin n, (0:ℂ)) + ∑ u, ∑ v, (stage g p R w u v).scalar)) = _
  simp_rw [stage_rate]
  rw [sum_const_zero,zero_add,Complex.ofReal_exp]
  congr 1
  unfold scalar rate
  push_cast
  rw [mul_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro u _
  ring

#print axioms total
#print axioms rate
#print axioms stage_rate
#print axioms positive_factor
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

