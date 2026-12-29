import LoopMarkedRodBudget
/-!
# A preoccupation barrier stable under arbitrary erasures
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
namespace Rod
open Ink (slot)
open Panel
variable {m n : ℕ}
variable {r : ℕ} {N M : Shape}


variable (p : Rule n) (a : ℂ) (e : Fin m → Fin n × Color × Color)
    (U V : Finset (Fin m)) (F G H : Series (Fin m))
open NormedSpace
variable {e} {ι : Type} (s : ι → Piece e) (P Q : Finset ι) (i : ι)
variable (J : Finset ι) (d : ℕ+) (level : ι → ℕ) (debt : ι → ℝ)

lemma fee_insert (j : Fin m) :
    fee s debt (insert j U) i ≤ fee s debt U i + toll s (slot e j) i := by
  have k : footprint e (insert j U) = insert (slot e j) (footprint e U) := by
    simp [footprint]
  simp only [fee,toll,k,Finset.disjoint_insert_left]
  have h := (s i).nn
  split_ifs <;> first | linarith only [h] | tauto

theorem cap_pos : 0 < cap s d debt P U := Real.exp_pos _

variable {p a s J d level debt} (b : Budget p a s J d level debt) (h : P ⊆ J)

include b h in
theorem Budget.cap_mono (q : Q ⊆ P) : cap s d debt Q U ≤ cap s d debt P U := by
  rw [cap,cap,Real.exp_le_exp]
  exact sub_le_sub (sum_le_sum_of_subset_of_nonneg q
    (fun j g _ => b.fee_nn U j (h g))) le_rfl

include b h in
theorem Budget.cap_insert (j : Fin m) :
    cap s d debt P (insert j U) ≤ cap s d debt P U := by
  by_cases m : j ∈ U
  · rw [insert_eq_of_mem m]
  have a := sum_le_sum (s:=P) (fun i _ => fee_insert U s i debt j)
  rw [sum_add_distrib] at a
  have k := (sum_le_sum_of_subset_of_nonneg h (fun i _ _ =>
    toll_nn s i (slot e j))).trans (b.incidence (slot e j))
  rw [cap,cap,Real.exp_le_exp,card_insert_of_notMem m,Nat.cast_add,Nat.cast_one,add_mul,
    one_mul]
  linarith only [a,k]

include b h in
theorem Budget.cap_union :
    cap s d debt P (U ∪ V) ≤ cap s d debt P U := by
  induction V using Finset.induction_on with
  | empty => rw [union_empty]
  | insert j V _ ih =>
    rw [union_insert]
    exact (b.cap_insert _ P h j).trans ih

#print axioms fee_insert
#print axioms cap_pos
#print axioms Budget.cap_mono
#print axioms Budget.cap_insert
#print axioms Budget.cap_union
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

