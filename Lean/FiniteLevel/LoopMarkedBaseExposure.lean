import LoopMarkedBaseRemainder
/-!
# Only later barriers are charged when starting with a unitary sheet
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
open Rod
open NormedSpace
variable (P : Finset (Item n h)) (U : Finset (Fin m))
variable {A T : ℝ} (a : 0 ≤ A)
    (rows : ∀ u x, rowLoad (stock g D p R w) level x u ≤ A)
    (c : ∀ x, timeHalo p R w x ≤ T)

def expense (k : Item n h) :=
  (stock g D p R w k).cost * impact (stock g D p R w) k (Rod.round univ level k)

include a rows c in
lemma later_impact :
    later (expense g D p R w) ≤ n * ((coefficient d*T)*A) := by
  unfold later expense
  refine (sum_le_sum (fun k _ => impact_paid _ _ (.inr k) rows)).trans ?_
  rw [sum_comm]
  simp_rw [← sum_mul]
  have z (x : Fin n) :
      later (fun k => ((level k:ℝ)+1)*barrierAt (stock g D p R w) x k)*A ≤
      coefficient d*T*A := by
    rw [load_later]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (c x) (coefficient_nn d)) a
  simpa [later,← sum_mul] using sum_le_sum (s:=univ) (fun x _ => z x)

include a rows c in
lemma later_debt :
    later (due g D p R w) ≤ 13*(n * ((coefficient d*T)*A)) + 2*(coefficient d * crossSum p R w) := by
  have k : later (due g D p R w) ≤
      13 * later (expense g D p R w) + 2 * later (raw g D p R w) := by
    rw [later,later,later,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum (fun _ _ => per_item _ _ _ _ _ _)
  rw [raw_later] at k
  exact k.trans (add_le_add (mul_le_mul_of_nonneg_left (later_impact _ _ _ _ _ a rows c)
    (by norm_num)) le_rfl)

#print axioms later_impact
#print axioms later_debt
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

