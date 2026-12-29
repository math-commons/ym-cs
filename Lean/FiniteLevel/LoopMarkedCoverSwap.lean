import LoopMarkedCoverLoad
/-!
# Charging each interval intersection to an actually occupied site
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


variable {ι : Type} [Fintype ι] {e : Fin m → Fin n × Color × Color}
    (s : ι → Piece e) (f : ι → ℕ) (x : Fin n) (k : ι) (J : Finset ι)

omit [Fintype ι] in
lemma impact_le :
    Rod.impact s k J ≤
      ∑ x ∈ (s k).hull, ∑ j ∈ J, paidAt s x j := by
  rw [sum_comm,Rod.impact,sum_filter]
  apply sum_le_sum
  intro j _
  split
  next h =>
    obtain ⟨x,a,b⟩ := Finset.not_disjoint_iff.mp h
    have y := single_le_sum (f:=fun x => paidAt s x j)
      (fun x _ => paid_nn s x j) b
    rwa [show paidAt s x j = (s j).cost by rw [paidAt,if_pos a]] at y
  exact sum_nonneg (fun u _ => paid_nn s u j)

variable {A B : ℝ} (p : ∀ u x, rowLoad s f x u ≤ A) (q : ∀ x, totalLoad s f x ≤ B)

include p in
lemma impact_paid :
    (s k).cost * Rod.impact s k (Rod.round univ f k) ≤
      ∑ x, ((f k:ℝ)+1)*barrierAt s x k*A := by
  refine (mul_le_mul_of_nonneg_left (impact_le s k _) (s k).nn).trans ?_
  rw [mul_sum]
  have z (x) : ((f k:ℝ)+1)*barrierAt s x k*A =
      if x ∈ (s k).hull then (s k).cost * (((f k:ℝ)+1)*A) else 0 := by
    rw [barrierAt]
    split <;> ring
  simp_rw [z,← sum_filter,filter_mem_eq_inter,univ_inter]
  apply sum_le_sum
  intro x _
  rw [earlier]
  refine mul_le_mul_of_nonneg_left ?_ (s k).nn
  simpa using sum_le_sum (s:=range (f k + 1)) (fun u _ => p u x)

include p q in
theorem total_impact (a : 0 ≤ A) :
    (∑ k, (s k).cost * Rod.impact s k (Rod.round univ f k)) ≤ n * (B*A) := by
  refine (sum_le_sum (fun k _ => impact_paid s f k p)).trans ?_
  rw [sum_comm]
  have b := sum_le_sum (s:=univ) (fun x _ => mul_le_mul_of_nonneg_right (q x) a)
  simp_rw [← sum_mul]
  simpa [totalLoad,← sum_mul] using b

#print axioms impact_le
#print axioms impact_paid
#print axioms total_impact
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

