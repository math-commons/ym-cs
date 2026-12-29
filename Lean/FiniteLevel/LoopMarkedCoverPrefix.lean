import LoopMarkedCoverBodies
/-!
# Chronological body incidence including the deterministic terminal fillers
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

lemma filler_sum :
    (∑ j, paidAt (stock g D p R w) x (.inl j)) = (filler g x D).cost := by
  change (∑ j, if x ∈ ({j} : Finset (Fin n)) then (filler g j D).cost else 0) = _
  simp

lemma row_split (t : ℕ) :
    rowLoad (stock g D p R w) level x t =
      (if 0 = t then (filler g x D).cost else 0) +
      ∑ u, if u.val+1 = t then ∑ v, paidAt (stage g p R w u) x v else 0 := by
  rw [rowLoad,Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  · by_cases y : 0 = t
    · simpa only [level,if_pos y] using filler_sum g D p R w x
    simp [level,y]
  apply sum_congr rfl
  intro u _
  by_cases y : u.val+1 = t
  · simp only [level,if_pos y]
    rfl
  simp [level,y]

lemma at_most_one (t : ℕ) (F : Fin h → ℝ) {A : ℝ} (b : 0 ≤ A) (q : ∀ i, F i ≤ A) :
    (∑ i : Fin h, if i.val+1=t then F i else 0) ≤ A := by
  by_cases y : ∃ i : Fin h, i.val+1=t
  · obtain ⟨i,u⟩ := y
    rw [sum_eq_single_of_mem i (mem_univ _) _,if_pos u]
    · exact q i
    intro j _ x
    exact if_neg (by omega)
  push Not at y
  simp only [if_neg (y _),sum_const_zero]
  exact b

lemma full_row {L P : ℝ} (l : 0 ≤ L) (f : 0 ≤ P)
    (j : (filler g x D).cost ≤ P)
    (z : ∀ u, symmetric (R u) ∧ ∀ j, ∑ i, |R u j i| ≤ L)
    (t : ℕ) :
    rowLoad (stock g D p R w) level x t ≤ P + 3*(coefficient d*L) := by
  rw [row_split]
  exact add_le_add (by split <;> assumption)
    (at_most_one t _ (mul_nonneg (by norm_num) (mul_nonneg (coefficient_nn _) l))
      (fun u => at_level _ _ _ _ _ _ (z u).1 (z u).2))

#print axioms filler_sum
#print axioms row_split
#print axioms at_most_one
#print axioms full_row
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

