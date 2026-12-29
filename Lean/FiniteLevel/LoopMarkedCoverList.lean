import LoopMarkedCoverActive
/-!
# Chronological summation separates the unweighted and time-weighted incidence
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


variable (p : Panel.Rule n) (w : ∀ i j, Choice p i j)
    (x : Fin n) {h : ℕ} (R : Fin h → MatrixAt n)

def load : List (MatrixAt n) → ℝ
  | [] => 0
  | A :: Y => (|A x x| + halo p w x A) + load Y

def weightedLoad : List (MatrixAt n) → ℝ
  | [] => 0
  | A :: Y => 2*(|A x x| + halo p w x A) + (weightedLoad Y + load p w x Y)

def leakage : List (MatrixAt n) → ℝ
  | [] => 0
  | A :: Y => residue p w A + leakage Y

lemma load_ofFn : load p w x (List.ofFn R) = ∑ u, (|R u x x| + halo p w x (R u)) := by
  induction h with
  | zero => simp [load]
  | succ n ih =>
    rw [List.ofFn_succ,load,Fin.sum_univ_succ,ih]

lemma weighted_ofFn : weightedLoad p w x (List.ofFn R) = timeHalo p R w x := by
  induction h with
  | zero => simp [weightedLoad,timeHalo]
  | succ n ih =>
    rw [List.ofFn_succ,weightedLoad,timeHalo,Fin.sum_univ_succ,ih,load_ofFn,timeHalo,
      ← sum_add_distrib,Fin.val_zero,Nat.cast_zero,zero_add]
    congr 1
    apply sum_congr rfl
    intro i _
    simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one]
    ring

lemma leakage_ofFn : leakage p w (List.ofFn R) = crossSum p R w := by
  induction h with
  | zero => simp [leakage,crossSum]
  | succ n ih =>
    rw [List.ofFn_succ,leakage,crossSum,Fin.sum_univ_succ,ih]
    rfl

#print axioms load_ofFn
#print axioms weighted_ofFn
#print axioms leakage_ofFn
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

