import LoopMarkedInkFill
/-!
# A contractive four-entry alphabet for a real list of matrix slots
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

open NormedSpace
variable (e : Fin m ≃ Fin n × Color × Color)
    (D : Fin n → Block) (F : Series (Fin m))

def entryDiff (j : Fin m) := D (slot e j) (left e j) (right e j) -
  (1:Block) (left e j) (right e j)

lemma insert_all : filling e univ 1 (entryDiff e D) = D := by
  funext i
  ext a c
  rw [filling,Matrix.add_apply,Matrix.sum_apply,
    Finset.sum_eq_single_of_mem (e.symm (i,a,c)) (mem_univ _) _]
  · simp [slot,left,right,basis,entryDiff]
    rw [show left e (e.symm (i,a,c)) = a by simp [left],
        show right e (e.symm (i,a,c)) = c by simp [right]]
    abel
  intro j _ h
  have g : e j ≠ (i,a,c) := fun q => h (e.apply_eq_iff_eq.mp (by simp [q]))
  by_cases k : (e j).1 = i
  · by_cases b : (e j).2.1 = a
    · have w : (e j).2.2 ≠ c := fun r => g (Prod.ext k (Prod.ext b r))
      simp [basis,slot,right,k,w]
    simp [basis,slot,left,k,b]
  simp [slot,k]

def linearForm := ∑ j, Square.letter j (entryDiff e D j)

theorem unpack :
    readout e 1 (exp (linearForm e D) * F) = readout e D F := by
  rw [linearForm,filled,insert_all]

theorem exact_product : readout e 1 (exp (linearForm e D)) = closure D := by
  rw [← mul_one (exp (linearForm e D)),unpack,constant]

theorem product_cost (b : ∀ i, ‖D i‖ ≤ 1) :
    ‖readout e 1 (exp (linearForm e D) * F)‖ ≤ ‖F‖ := by
  rw [unpack]
  exact contract e D F b

#print axioms insert_all
#print axioms unpack
#print axioms exact_product
#print axioms product_cost
end Ink
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
