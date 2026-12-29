import LoopMarkedPairSumBasis
/-!
# Exact insertion of a matrix unit in a bare Wilson contact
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
variable (h : i ∉ footprint e U) (w : r ∈ fibre e i)

lemma no_tag (h : i ∉ footprint e U) (w : r ∈ fibre e i) : r ∉ U :=
  fun v => h (mem_image.mpr ⟨r,v,(here _ _ _).mp w⟩)

lemma no_entry (h : i ∉ footprint e U) : Ink.localSet e U i = ∅ := by
  apply eq_empty_of_forall_notMem
  intro r g
  obtain ⟨u,v⟩ := mem_filter.mp g
  exact h (mem_image.mpr ⟨r,u,v⟩)

lemma pin_unit (h : i ∉ footprint e U) : Ink.test e U 1 i = 1 := by
  simp [Ink.test,no_entry e i U h,Ink.piece]

include h w in
lemma tagged :
    Ink.test e (insert r U) 1 = pinned i (Ink.test e U 1) (Ink.basis e r) := by
  funext j
  by_cases q : j = i
  · subst j
    rw [pinned_at,Ink.test,Ink.local_insert,if_pos ((here _ _ _).mp w),no_entry _ _ _ h,
      insert_empty_eq,Ink.piece_single]
  rw [pinned_off _ _ _ _ q,Ink.test,Ink.local_insert,if_neg (by rw [(here _ _ _).mp w];exact Ne.symm q)]
  rfl

lemma tagOne : Square.key ({r} : Finset (Fin m)) = Finsupp.single r 1 := by simp [Square.key]

lemma letter_action (F : Series (Fin m)) :
    Rod.node p a e U (Square.letter r z * F) =
      if r ∈ U then 0 else z * Rod.node p a e (insert r U) F := by
  rw [Rod.node_sum]
  simp_rw [Square.letter,readAtom,← tagOne r,Square.key_unique.eq_iff]
  by_cases y : r ∈ U
  · simp [y,disjoint_singleton_right]
  simp [y,disjoint_singleton_right]

#print axioms no_tag
#print axioms no_entry
#print axioms pin_unit
#print axioms tagged
#print axioms letter_action
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

