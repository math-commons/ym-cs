import LoopMarkedInkWeight
/-!
# Exact exponentiation of one matrix-entry tag inside an arbitrary series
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

open NormedSpace

lemma pairs (f : Finset (Fin m) → Finset (Fin m) → ℂ) :
    (∑ U : Finset (Fin m), if j ∈ U then f U (U.erase j) else 0) =
    ∑ U : Finset (Fin m), if j ∈ U then 0 else f (insert j U) U := by
  simp_rw [← ite_not (j ∈ _) _ (0:ℂ)]
  rw [← sum_filter,← sum_filter]
  refine sum_bij (fun U _ => U.erase j) ?_ ?_ ?_ ?_
  · intro U _
    simp
  · intro U u V v r
    exact (insert_erase (mem_filter.mp u).2).symm.trans
      ((congrArg (insert j) r).trans (insert_erase (mem_filter.mp v).2))
  · intro V h
    exact ⟨insert j V,by simp,erase_insert (mem_filter.mp h).2⟩
  intro U h
  rw [insert_erase (mem_filter.mp h).2]

theorem translate :
    readout e D (exp (Square.letter j z) * F) = readout e (changeOne e D j z) F := by
  rw [readout,readout,collect_eval,collect_eval]
  simp_rw [Square.act,weight_change,mul_add,add_mul,mul_ite_zero,ite_mul,
    zero_mul,sum_add_distrib]
  congr 1
  simp_rw [mul_left_comm (weight e _ D) z,← mul_assoc z]
  exact pairs j (fun U V => z * weight e U D * entry (Square.key V) F)

#print axioms pairs
#print axioms translate
end Ink
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
