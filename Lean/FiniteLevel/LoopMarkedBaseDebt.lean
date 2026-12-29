import LoopMarkedBaseExposure
/-!
# Chronological cost above the stationary prediction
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
variable {L T P : ℝ}
    (l : 0 ≤ L) (f : 0 ≤ P)
    (fw : ∀ x, (filler g x D).cost ≤ P)
    (z : ∀ u, symmetric (R u) ∧ ∀ j, ∑ i, |R u j i| ≤ L)

variable (c : ∀ x, timeHalo p R w x ≤ T)

def noisePrice (n : ℕ) (d : ℕ+) (P L T H : ℝ) :=
  13*(n*(coefficient d*T*(P+3*(coefficient d*L)))) + 2*(coefficient d*H)

include fw c l f z in
lemma residual_price {H : ℝ} (a : crossSum p R w ≤ H) :
    later (due g D p R w) ≤ noisePrice n d P L T H := by
  have u := coefficient_nn d
  have q := later_debt g D p R w (A:=P+3*(coefficient d*L)) (by positivity)
    (fun t x => full_row g D p R w x l f (fw x) z t) c
  exact q.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a u) zero_le_two))

#print axioms noisePrice
#print axioms residual_price
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

