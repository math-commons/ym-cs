import LoopMarkedQuietScalar
/-!
# A quadratic price for the leading exact contraction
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
variable (a : 0 ≤ T) (b : 0 ≤ H) (m₀ : Price g 1 p R w) (u₀ : Orthogonal p w g R)

include l z c leak a b m₀ u₀ in
theorem clean_price :
    ‖Rod.process p (Panel.factor d) (stock g 1 p R w) univ ∅ - p.fn 1‖ ≤
      firstError (balancedPrice n d L T) (coefficient d*H) (coefficient d*T) *
        Real.exp (∑ k, due g 1 p R w k) := by
  have c₀ := coefficient_nn d
  have t := all_paid g 1 p R w m₀
  have e := t.separate p (fun j => blank_toll g p R w j c) (by positivity)
    (settled p w) (fun i _ => u₀ i)
  refine e.trans (mul_le_mul_of_nonneg_right (add_le_add
    (balanced_cost g p R w l z c) ?_) (Real.exp_pos _).le)
  have nn : 0 ≤ ∑ k, due g 1 p R w k := sum_nonneg fun i j => t.debt_nn i j
  have r := all_bound g p R w l z c leak
  exact mul_le_mul (raw_bound g p R w leak)
    (add_le_add r (le_of_eq (by ring))) (by positivity) (by positivity)

#print axioms clean_price
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

