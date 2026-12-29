import LoopMarkedQuietStock
/-!
# The total balanced ticket price at the trivial field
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

variable {L T P H : ℝ}
    (l : 0 ≤ L)
    (z : ∀ u, symmetric (R u) ∧ ∀ j, ∑ i, |R u j i| ≤ L)
    (c : ∀ x, timeHalo p R w x ≤ T)
    (leak : crossSum p R w ≤ H)

def retained (k : Item n h) :=
  if settled p w k then due g 1 p R w k else 0

lemma retained_cost :
    retained g p R w k ≤ 13 * ((stock g 1 p R w k).cost *
      Rod.impact (stock g 1 p R w) k (Rod.round univ level k)) := by
  unfold retained
  split
  next y =>
    have t := per_item g 1 p R w k
    simpa only [raw,if_pos y,mul_zero,add_zero] using t
  exact mul_nonneg (by norm_num) (mul_nonneg (Rod.Piece.nn _) (Rod.impact_nn _ _ _))

def balancedPrice (n : ℕ) (d : ℕ+) (L T : ℝ) :=
  13*(n*(coefficient d*T*(3*(coefficient d*L))))

include l z c in
lemma balanced_cost : (∑ k, retained g p R w k) ≤ balancedPrice n d L T := by
  have n₀ := coefficient_nn d
  have fw (x : Fin n) := (blank_cost x g).le
  have b := total_impact (stock g 1 p R w) level
    (fun u x => full_row g 1 p R w x l le_rfl (fw x) z u)
    (fun x => full_load _ _ _ _ _ x fw c) (by positivity)
  simp only [zero_add] at b
  refine (sum_le_sum (fun k _ => retained_cost g p R w k)).trans ?_
  rw [← mul_sum,balancedPrice]
  exact mul_le_mul_of_nonneg_left b (by norm_num)

#print axioms retained_cost
#print axioms balanced_cost
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

