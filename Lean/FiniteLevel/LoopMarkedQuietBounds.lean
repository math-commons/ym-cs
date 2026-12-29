import LoopMarkedQuietDebt
/-!
# Scalar majorants for the unclaimed and total debt at the identity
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

include leak in
lemma raw_bound :
    (∑ k, raw g 1 p R w k) ≤ coefficient d * H := by
  rw [all_raw]
  simp only [blank_cost,sum_const_zero,zero_add]
  exact mul_le_mul_of_nonneg_left leak (coefficient_nn d)

include l z c leak in
lemma all_bound :
    (∑ k, due g 1 p R w k) ≤ balancedPrice n d L T + 2 * (coefficient d * H) := by
  have a := scalar_debt g 1 p R w l le_rfl (fun x => (blank_cost x g).le) z c leak
  simpa only [majorizer,mul_zero,zero_add,balancedPrice] using a

include c in
lemma blank_toll : toll g 1 p R w x ≤ 2 * (coefficient d*T) := by
  simpa only [zero_add] using scalar_toll g 1 p R w x (fun j => (blank_cost j g).le) c

def Orthogonal (p : Panel.Rule n) (w : ∀ i j, Choice p i j) (g : Fin m ≃ Fin (4*n) × Fin d.val)
    (R : Fin h → MatrixAt n) :=
  ∀ k, ¬ settled p w k → Rod.Quiet p (Panel.factor d) (stock g 1 p R w k) ∧
    (stock g 1 p R w k).body.card ≤ 2

lemma traces_orthogonal {a b : ℕ} (w : ∀ i j, Choice (twoTrace a b) i j)
    (g : Fin m ≃ Fin (4*(a+b)) × Fin d.val)
    (R : Fin h → MatrixAt (a+b)) (y : Within (n:=a) (o:=b) w) :
    Orthogonal (twoTrace a b) w g R := two_quiet g w y R

#print axioms raw_bound
#print axioms all_bound
#print axioms blank_toll
#print axioms traces_orthogonal
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

