import LoopMarkedPairSumSettle
/-!
# A level-indexed inventory of the exact marked physical polynomial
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

abbrev Cell (n : ℕ) := Fin n ⊕ (Fin n × Fin n)
abbrev Item (n h : ℕ) := Fin n ⊕ (Fin h × Cell n)

def level : Item n h → ℕ
  | .inl _ => 0
  | .inr (u,_) => u.val+1

def stage (u : Fin h) : Cell n → Piece (Panel.labels g)
  | .inl i => self g i (R u i i)
  | .inr (i,j) => couple g (R u i j) (w i j)

def stock : Item n h → Piece (Panel.labels g)
  | .inl i => filler g i D
  | .inr (u,v) => stage g p R w u v

def settled : Item n h → Prop
  | .inl _ => False
  | .inr (_,.inl _) => True
  | .inr (_,.inr (i,j)) => (w i j).claimed

lemma stage_sum (u : Fin h) :
    (∑ v, (stage g p R w u v).series) = polynomial (Panel.labels g) (R u) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,decomposition]
  rfl

theorem stock_sum :
    (∑ k, (stock g D p R w k).series) =
      Panel.background g D + ∑ u, polynomial (Panel.labels g) (R u) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,background]
  congr 1
  apply sum_congr rfl
  intro u _
  exact stage_sum _ _ _ _ _

theorem stock_balance (k : Item n h) (x : settled (h:=h) p w k) :
    Rod.Balanced p (Panel.factor d) (stock g D p R w k) := by
  rcases k with _|⟨u,i|⟨i,j⟩⟩
  · exact False.elim x
  · exact self_ok _ _ _ _
  exact couple_ok _ _ _ x

#print axioms level
#print axioms stock
#print axioms stage_sum
#print axioms stock_sum
#print axioms stock_balance
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

