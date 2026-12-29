import LoopMarkedPairSumContent
/-!
# Activity decomposition by physical slot and ordered physical pair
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


variable (e : Fin m → Fin n × Color × Color) (i j : Fin n)
    (A : Fin n → Fin n → ℝ) (D : Fin n → Block) (X Y : Block)
    (r t : Fin m) (z : ℂ)

def fibre := univ.filter (fun r => slot e r = i)

def single (i : Fin n) (X : Block) :=
  ∑ r ∈ fibre e i, Square.letter r (X (Ink.left e r) (Ink.right e r))

def cross (i j : Fin n) (y : ℝ) :=
  ∑ r ∈ fibre e i, ∑ t ∈ fibre e j,
    pairLetter r t ((y:ℂ)*casimir (Ink.left e r) (Ink.right e r)
      (Ink.left e t) (Ink.right e t)/2)

def solo (y : ℝ) : Block := (-((3*y:ℝ):ℂ)/2) • (1:Block)

lemma here : r ∈ fibre e i ↔ slot e r = i := by simp [fibre]

lemma order {R : Type} [AddCommMonoid R] (f : Fin m → R) :
    (∑ r, f r) = ∑ i, ∑ r ∈ fibre e i, f r := by
  exact (sum_fiberwise_of_maps_to (g:=slot e) (fun _ _ => mem_univ _) _).symm

lemma diagonal_terms :
    (∑ i, Square.letter i (diagonal e A i)) =
      ∑ i, single e i (solo (A i i)) := by
  rw [order e]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j h
  simp [diagonal,solo,(here _ _ _).mp h,Matrix.one_apply]

lemma cross_terms :
    (∑ i, ∑ j, pairLetter i j (entries e A i j / 2)) =
      ∑ i, ∑ j, cross e i j (A i j) := by
  rw [order e]
  apply sum_congr rfl
  intro i _
  unfold cross
  rw [sum_comm (s:=univ) (t:=fibre e i)]
  apply sum_congr rfl
  intro r h
  rw [order e]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro t k
  rw [entries,(here _ _ _).mp h,(here _ _ _).mp k]

theorem decomposition :
    polynomial e A = (∑ i, single e i (solo (A i i))) +
      ∑ i, ∑ j, cross e i j (A i j) := by
  rw [polynomial,joint,diagonal_terms,cross_terms]

#print axioms here
#print axioms order
#print axioms diagonal_terms
#print axioms cross_terms
#print axioms decomposition
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

