import LoopMarkedPairSumErase
/-!
# Frozen signed one-step jets assemble without any label-order convention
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


variable (c : Fin m → ℂ) (q : Fin m → Fin m → ℂ)
    (x : Fin m → ℂ) (i j : Fin m)

lemma rooted (M : Shape) (s : ∀ i j, q i j = q j i) :
    frozen 0 (Slot.block M c q i) = touch {i} (joint c q) := by
  apply YMCS.Degrees.germ_ext
  filter_upwards with x hx
  have z := rc_unit hx
  have k : disk (Sum.elim (0 : AngleSlot M → ℂ) (rc x)) := by
    rintro (j|j)
    · simp
    exact z _
  change ev (rc x) _ = ev (rc x) _
  rw [freeze_ev _ (by intro; simp) _ _ z,block_read _ _ _ _ k,touch,ev_eq _ z,
    map_sub,← ev_eq _ z,← ev_eq _ z,ev_cut,PairSum.read _ _ _ z,
    PairSum.read _ _ _ (mask_disk _ z),deleting _ _ _ _ s]
  rfl

theorem recovered (M : Shape) (s : ∀ i j, q i j = q j i) :
    Ink.assemble (fun i => frozen 0 (Slot.block M c q i)) = joint c q := by
  simp_rw [rooted c q _ M s]
  exact Ink.recover _ (joint_zero c q)

lemma assemble_add (F G : Fin m → Series (Fin m)) :
    Ink.assemble (fun i => F i + G i) = Ink.assemble F + Ink.assemble G := by
  rw [Ink.assemble,Ink.assemble,Ink.assemble,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply YMCS.Degrees.same
  intro u
  rw [retain_entry,AbsoluteSeries.add,AbsoluteSeries.add,retain_entry,retain_entry]
  split <;> simp

#print axioms rooted
#print axioms recovered
#print axioms assemble_add
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

