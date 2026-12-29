import LoopMarkedPairSumInsert
/-!
# Products of two slot insertions and exact exclusion of self-pairs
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
variable {d : ℕ+} (g : Fin m ≃ Fin (4*n) × Fin d.val)
variable (p : Panel.Rule n) (U : Finset (Fin m)) (a : ℂ)
    (y : ℝ)

lemma apart (u : i ≠ j) (w : r ∈ fibre e i) (h : j ∉ footprint e U) :
    j ∉ footprint e (insert r U) := by
  simp only [footprint,image_insert,(here _ _ _).mp w,mem_insert,not_or]
  exact ⟨u.symm,h⟩

lemma pins_commute (u : i ≠ j) :
    put j (pinned i D X) p Y = put i (pinned j D Y) p X := by
  change p.fn (Function.update (Function.update D i X) j Y) =
    p.fn (Function.update (Function.update D j Y) i X)
  rw [Function.update_comm u]

theorem at_two (u : i ≠ j) (h : i ∉ footprint (Panel.labels g) U)
    (k : j ∉ footprint (Panel.labels g) U) :
    Rod.node p (Panel.factor d) (Panel.labels g) U
      (single (Panel.labels g) i X * single (Panel.labels g) j Y) =
      Panel.factor d ^ U.card * put i (pinned j (Ink.test (Panel.labels g) U 1) Y) p X := by
  rw [single,sum_mul,map_sum,← build_linear i X g,Finset.mul_sum]
  apply sum_congr rfl
  intro r w
  have z := no_tag _ _ _ _ h w
  rw [letter_action,if_neg z,at_one _ _ _ _ _ (apart _ _ _ _ _ u w k),card_insert_of_notMem z,
    pow_succ,tagged _ _ _ _ h w,pins_commute _ _ _ _ _ _ u]
  ring

theorem at_same :
    Rod.node p a e U (single e i X * single e i Y) = 0 := by
  rw [single,sum_mul,map_sum]
  apply sum_eq_zero
  intro r w
  rw [letter_action]
  split
  · rfl
  have h : ¬ Disjoint (footprint e (insert r U)) ({i} : Finset (Fin n)) := by
    simp [footprint,(here _ _ _).mp w]
  rw [← mul_one (single e i Y),Rod.conflict _ _ _ _ _ _ (single_body _ _ _) h,mul_zero]

#print axioms apart
#print axioms pins_commute
#print axioms at_two
#print axioms at_same
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

