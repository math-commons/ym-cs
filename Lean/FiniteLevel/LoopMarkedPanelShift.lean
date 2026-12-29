import LoopMarkedPanelRead
/-!
# Rescaling every occupied tag in the full matrix translation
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
namespace Panel
open Ink
variable {m n : ℕ}
variable {r : ℕ} {N M : Shape}


variable (p : Rule n) (a : ℂ) (e : Fin m → Fin n × Color × Color)
    (U : Finset (Fin m)) (D : Fin n → Block) (F : Series (Fin m))
    (j : Fin m) (z : ℂ)
open NormedSpace

theorem weighted_change :
    weighted p a e U (changeOne e D j (a*z)) = weighted p a e U D +
      if j ∈ U then 0 else z * weighted p a e (insert j U) D := by
  unfold weighted
  split
  next h =>
    rw [add_zero]
    congr 2
    funext i
    by_cases y : i = slot e j
    · subst i
      exact occupied e _ _ _ ⟨j,(local_mem e U j).mpr h⟩
    rw [Ink.test,Ink.test,changeOne,Function.update_of_ne y]
  next h =>
    rw [p.add (a*z) _ _ _ (slot e j) (Ink.selected e U D j (a*z) h) ?_,
      card_insert_of_notMem h,pow_succ]
    · ring
    intro i y
    simp [Ink.test,changeOne,local_insert,y,y.symm]

theorem decode_shift :
    decode p a e D (exp (Square.letter j z) * F) = decode p a e (changeOne e D j (a*z)) F := by
  rw [decode,decode,collect_eval,collect_eval]
  simp_rw [Square.act,weighted_change,mul_add,add_mul,mul_ite_zero,ite_mul,
    zero_mul,sum_add_distrib]
  congr 1
  simp_rw [mul_left_comm (weighted p a e _ D) z,← mul_assoc z]
  exact pairs j (fun U V => z * weighted p a e U D * entry (Square.key V) F)

#print axioms weighted_change
#print axioms decode_shift
end Panel
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

