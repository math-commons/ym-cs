import WSignalStock
/-!
# Four distinct matrix slots in the replicated trace contraction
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
open Matrix NormedSpace

namespace PairSum
open Rod (footprint)
variable {m n : ℕ} {d : ℕ+}
    (g : Fin m ≃ Fin (4*n) × Fin d.val)
    (p : Panel.Rule n)
    (U : Finset (Fin m))
    (i j k r : Fin n) (X Y Z T : Block)

lemma pins_swap (D : Fin n → Block) (u : i ≠ j) :
    pinned j (pinned i D X) Y = pinned i (pinned j D Y) X :=
  by unfold pinned; rw [Function.update_comm u]

theorem at_three (u : i ≠ j) (v : i ≠ k) (w : j ≠ k)
    (a : i ∉ footprint (Panel.labels g) U)
    (b : j ∉ footprint (Panel.labels g) U)
    (c : k ∉ footprint (Panel.labels g) U) :
    Rod.node p (Panel.factor d) (Panel.labels g) U
      (single (Panel.labels g) i X * (single (Panel.labels g) j Y * single (Panel.labels g) k Z)) =
      Panel.factor d ^ U.card *
        put i (pinned j (pinned k (Ink.test (Panel.labels g) U 1) Z) Y) p X := by
  rw [single,sum_mul,map_sum,← build_linear i X g,Finset.mul_sum]
  apply sum_congr rfl
  intro q h
  have z := no_tag _ _ _ _ a h
  rw [letter_action,if_neg z,at_two _ _ _ _ _ _ _ w
    (apart _ _ _ _ _ u h b) (apart _ _ _ _ _ v h c),card_insert_of_notMem z,
    pow_succ,tagged _ _ _ _ a h,pins_swap _ _ _ _ _ v,pins_commute _ _ _ _ _ _ u]
  ring

theorem at_four (u : i ≠ j) (v : i ≠ k) (w : i ≠ r)
    (x : j ≠ k) (y : j ≠ r) (z : k ≠ r) :
    Panel.decode p (Panel.factor d) (Panel.labels g) 1
      ((single (Panel.labels g) i X * single (Panel.labels g) j Y) *
       (single (Panel.labels g) k Z * single (Panel.labels g) r T)) =
      p.fn (pinned i (pinned j (pinned k (pinned r 1 T) Z) Y) X) := by
  change _ = put i _ p _
  rw [empty_read,mul_assoc,single,sum_mul,map_sum,← build_linear i X g]
  apply sum_congr rfl
  intro q h
  have f (s : Fin n) : s ∉ footprint (Panel.labels g) ∅ := by simp [footprint]
  rw [letter_action,if_neg (notMem_empty q),at_three _ _ _ _ _ _ _ _ _ x y z
    (apart _ _ _ _ _ u h (f _)) (apart _ _ _ _ _ v h (f _))
    (apart _ _ _ _ _ w h (f _)),card_insert_of_notMem (notMem_empty q),
    card_empty,zero_add,pow_one,tagged _ _ _ _ (f i) h,empty_test,
    pins_swap _ _ _ _ _ w,pins_swap _ _ _ _ _ v,pins_commute _ _ _ _ _ _ u]
  ring

#print axioms pins_swap
#print axioms at_three
#print axioms at_four
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
