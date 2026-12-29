import LoopMarkedBaseSeed
/-!
# The residual activity excludes exactly the entire terminal sheet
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

def later (F : Item n h → ℝ) := ∑ j : Fin h × Cell n, F (.inr j)

lemma after_sheet (F : Item n h → ℝ) :
    (∑ k, F k) - ∑ k ∈ sheet n h, F k = later F := by
  rw [Fintype.sum_sum_type,sheet_sum,add_sub_cancel_left]
  rfl

lemma raw_later :
    later (raw g D p R w) = coefficient d * crossSum p R w := by
  rw [later,Fintype.sum_prod_type,crossSum,mul_sum]
  exact sum_congr rfl (fun u _ => direct_eq _ _ _ _ _ _)

lemma load_later :
    later (fun k => ((level k:ℝ)+1)*barrierAt (stock g D p R w) x k) =
      coefficient d * timeHalo p R w x := by
  rw [later,Fintype.sum_prod_type,timeHalo,mul_sum]
  apply sum_congr rfl
  intro u _
  rw [mul_left_comm,← halo_eq g p R w x u,mul_sum]
  apply sum_congr rfl
  intro v _
  rw [level,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two]
  rfl

#print axioms after_sheet
#print axioms raw_later
#print axioms load_later
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

