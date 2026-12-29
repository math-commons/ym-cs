import LoopMarkedCoverSigned
/-!
# The remaining incidence test and total cost expressed only in scalar Gram sums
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

def timeHalo := ∑ u : Fin h, (u.val+2:ℝ) * (|R u x x| + halo p w x (R u))

def crossSum := ∑ u, residue p w (R u)

def majorizer (n : ℕ) (d : ℕ+) (P L T H : ℝ) :=
  13*(n*((P+coefficient d*T)*(P+3*(coefficient d*L)))) + 2*(n*P+coefficient d*H)

variable (c : ∀ x, timeHalo p R w x ≤ T)

include fw c in
lemma full_load :
    totalLoad (stock g D p R w) level x ≤ P+coefficient d*T := by
  rw [total_eq]
  refine add_le_add (fw x) (le_trans ?_ (mul_le_mul_of_nonneg_left (c x) (coefficient_nn d)))
  rw [timeHalo,mul_sum]
  exact sum_le_sum (fun _ _ => by rw [mul_left_comm])

include fw c in
lemma scalar_toll :
    toll g D p R w x ≤ 2*(P+coefficient d*T) :=
  toll_bound _ _ _ _ _ _ (fun i => full_load _ _ _ _ _ i fw c)

include fw c l f z in
lemma scalar_debt {H : ℝ} (a : crossSum p R w ≤ H) :
    (∑ k, due g D p R w k) ≤ majorizer n d P L T H := by
  have n₀ := coefficient_nn d
  have b := debt_sum g D p R w
    (fun u x => full_row g D p R w x l f (fw x) z u)
    (fun x => full_load _ _ _ _ _ x fw c) (by positivity)
  rw [all_raw] at b
  refine b.trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_left
    (add_le_add (by simpa using sum_le_sum (s:=univ) (fun x _ => fw x))
      (mul_le_mul_of_nonneg_left a n₀)) zero_le_two

#print axioms timeHalo
#print axioms crossSum
#print axioms full_load
#print axioms scalar_toll
#print axioms scalar_debt
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

