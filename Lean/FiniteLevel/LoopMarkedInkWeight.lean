import LoopMarkedInkSupport
/-!
# Ordered closure is linear at one occupied position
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

lemma linear (A B C : Fin n → Block) (i : Fin n) (k : A i = B i + z • C i)
    (rest : ∀ j, j ≠ i → A j = B j ∧ B j = C j) :
    closure A = closure B + z * closure C := by
  rw [closure,closure,closure,← ColourPath.closed,← ColourPath.closed,← ColourPath.closed,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro η _
  let f (D : Fin n → Block) j := D j (ColourPath.left η j) (ColourPath.right η j)
  have x : f A i = f B i + z*f C i := by simp [f,k]
  have a : ∏ j ∈ univ.erase i, f A j = ∏ j ∈ univ.erase i, f B j :=
    prod_congr rfl (fun j h => by simp only [f,(rest j (mem_erase.mp h).1).1])
  have b : ∏ j ∈ univ.erase i, f C j = ∏ j ∈ univ.erase i, f B j :=
    prod_congr rfl (fun j h => by simp only [f,(rest j (mem_erase.mp h).1).2])
  unfold ColourPath.term
  rw [← mul_prod_erase univ (f A) (mem_univ i),← mul_prod_erase univ (f B) (mem_univ i),
    ← mul_prod_erase univ (f C) (mem_univ i),x,a,b]
  ring

theorem weight_change :
    weight e U (changeOne e D j z) = weight e U D +
      if j ∈ U then 0 else z * weight e (insert j U) D := by
  split
  next h =>
    rw [add_zero]
    apply congrArg closure
    funext i
    by_cases y : i = slot e j
    · subst i
      exact occupied e _ _ _ ⟨j,(local_mem e U j).mpr h⟩
    rw [test,test,changeOne,Function.update_of_ne y]
  next h =>
    refine linear z _ _ _ (slot e j) (selected e U D j z h) ?_
    intro i y
    simp [test,changeOne,local_insert,y,y.symm]

#print axioms linear
#print axioms weight_change
end Ink
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
