import LoopMarkedCoverSwap
/-!
# One weighted incidence and an unnormalized remainder replace the activation sum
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
variable (x : Fin n) (u : Fin h) (k : Item n h)

def raw (k : Item n h) := if settled p w k then 0 else (stock g D p R w k).cost

lemma per_item :
    due g D p R w k ≤ 13 * ((stock g D p R w k).cost *
      Rod.impact (stock g D p R w) k (Rod.round univ level k)) + 2*raw g D p R w k := by
  let s := stock g D p R w
  have t := (s k).trace.trans (self_included s level k)
  have a := mul_le_mul_of_nonneg_right t (s k).nn
  have b := mul_nonneg (s k).nn (Rod.impact_nn s (Rod.round univ level k) k)
  unfold due raw
  dsimp only
  dsimp only [s] at a b
  split <;> linarith only [a,b]

variable {A B : ℝ}
    (rows : ∀ u x, rowLoad (stock g D p R w) level x u ≤ A)
    (c : ∀ x, totalLoad (stock g D p R w) level x ≤ B)

include rows c in
theorem debt_sum (a : 0 ≤ A) :
    (∑ k, due g D p R w k) ≤ 13*(n * (B*A)) + 2*(∑ k, raw g D p R w k) := by
  refine (sum_le_sum fun k _ => per_item g D p R w k).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (total_impact _ _ rows c a) (by norm_num)) le_rfl

include c in
lemma toll_bound : toll g D p R w x ≤ 2*B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (c x) zero_le_two)
  rw [toll,totalLoad,mul_sum]
  apply sum_le_sum
  intro k _
  have y : Rod.toll (stock g D p R w) x k = 2*barrierAt (stock g D p R w) x k := by
    rw [Rod.toll,barrierAt]; split <;> simp
  rw [y]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
    (barrier_nn _ _ _) (le_add_of_nonneg_left (by positivity))) zero_le_two

#print axioms per_item
#print axioms debt_sum
#print axioms toll_bound
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

