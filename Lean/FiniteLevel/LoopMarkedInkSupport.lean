import LoopMarkedInkRead
/-!
# Translating one slot and killing a second entry of the same matrix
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
namespace Ink
variable {m n : ℕ}

variable (e : Fin m → Fin n × Color × Color) (U : Finset (Fin m))
    (D : Fin n → Block) (F : Series (Fin m))
    (j : Fin m) (z : ℂ)

lemma local_insert (i : Fin n) :
    localSet e (insert j U) i =
      if slot e j = i then insert j (localSet e U i) else localSet e U i := by
  unfold localSet
  rw [filter_insert]

lemma local_mem : j ∈ localSet e U (slot e j) ↔ j ∈ U := by simp [localSet]

lemma occupied (A B : Block) (h : U.Nonempty) : piece e A U = piece e B U := by
  rw [piece,piece,if_neg h.ne_empty,if_neg h.ne_empty]

lemma twice (A : Block) (y : U.Nonempty) (off : j ∉ U) :
    piece e A (insert j U) = 0 := by
  have no : ¬ ∃ i, insert j U = {i} := by
    rintro ⟨i,h⟩
    have a := mem_insert_self j U
    rw [h,mem_singleton] at a
    obtain ⟨k,b⟩ := y
    have v : k ∈ insert j U := mem_insert_of_mem b
    rw [h,mem_singleton] at v
    exact off ((v.trans a.symm) ▸ b)
  rw [piece,if_neg (insert_nonempty _ _).ne_empty,dif_neg no]

def changeOne := Function.update D (slot e j) (D (slot e j) + z • basis e j)

lemma selected (y : j ∉ U) :
    test e U (changeOne e D j z) (slot e j) =
      test e U D (slot e j) + z • test e (insert j U) D (slot e j) := by
  unfold test changeOne
  rw [Function.update_self,local_insert,if_pos rfl]
  by_cases h : localSet e U (slot e j) = ∅
  · rw [h,insert_empty_eq,piece_single]
    simp [piece]
  have a := nonempty_iff_ne_empty.mpr h
  rw [twice e _ _ _ a (mt (local_mem e U j).mp y),smul_zero,add_zero]
  exact occupied e _ _ _ a

#print axioms twice
#print axioms selected
end Ink
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
