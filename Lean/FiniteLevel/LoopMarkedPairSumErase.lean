import LoopMarkedPairSumLaw
/-!
# Masking one tag recovers its complete rooted quadratic jet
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


variable (c : Fin m → ℂ) (q : Fin m → Fin m → ℂ)
    (x : Fin m → ℂ) (i j : Fin m)

lemma evaluate_split (s : ∀ i j, q i j = q j i) :
    evaluateAt c q x = jet c q i x +
      ((∑ a ∈ univ.erase i, x a*c a) +
        ∑ a ∈ univ.erase i, ∑ b ∈ univ.erase i, (x a*x b)*(q a b/2)) := by
  have k := row_column i (fun a b => (x a*x b)*(q a b/2))
    (by intro a b; rw [s a b,mul_comm (x a)])
  rw [evaluateAt,← add_sum_erase univ (fun j => x j*c j) (mem_univ i),k,jet,mul_sum]
  have g (j : Fin m) : 2 * (x i * x j * (q i j / 2)) = x i*x j*q i j := by ring
  simp_rw [g]
  ring

lemma mask_off (h : j ∈ univ.erase i) : mask {i} x j = x j := by
  simp [mask,(mem_erase.mp h).1]

lemma deleting (s : ∀ i j, q i j = q j i) :
    evaluateAt c q x - evaluateAt c q (mask {i} x) = jet c q i x := by
  rw [evaluate_split _ _ _ i s,evaluate_split _ _ _ i s]
  have u : jet c q i (mask {i} x) = 0 := by simp [jet,mask]
  rw [u,zero_add,add_sub_assoc]
  refine add_eq_left.mpr (sub_eq_zero.mpr (congrArg₂ (·+·) ?_ ?_))
  · exact sum_congr rfl (fun j h => by rw [mask_off _ _ _ h])
  exact sum_congr rfl (fun j h => sum_congr rfl (fun k v => by
    rw [mask_off _ _ _ h,mask_off _ _ _ v]))

#print axioms evaluate_split
#print axioms mask_off
#print axioms deleting
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

