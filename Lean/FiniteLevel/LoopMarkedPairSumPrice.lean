import LoopMarkedPairSumGram
/-!
# A full diameter-weighted price for each leading physical jet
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


variable {l : ℕ+} {ε δ : ℝ} (e : Fin m → Fin n × Color × Color)
    (U : Fin n → Model l M ε δ) (A B : Fin n → Fin n → ℝ)
variable (q : Fin m → Site (fine l M)) (a c : Fin m → Color)
    (L : Fin m → Model l M ε δ) (Y : Series (Var M m))
    {σ : ℝ} (hσ : 0 ≤ σ) {b r : ℝ}
    (h : ∀ i, cost (leaves hσ q i) (touch (Slot.labels M i) Y) ≤ b)
    (k : Calculated q a c L Y hσ r) (i : Fin m)

include h k in
theorem bill :
    ∑ j, (leaves hσ q i).val (Slot.key M i j) *
      ‖predicted (singleEntry L a c) (fullPair L a c) i j‖ ≤ b+r := by
  let A := touch (Slot.labels M i) Y
  let B := touch (Slot.labels M i) (deposit Y) -
    Slot.block M (singleEntry L a c) (fullPair L a c) i
  let f := fun j => entry (Slot.key M i j) A
  let g := fun j => entry (Slot.key M i j) B
  have v := (projected M i (leaves hσ q i) A f (fun _ => rfl)).trans (h i)
  have u := (projected M i (leaves hσ q i) B g (fun _ => rfl)).trans (k i)
  refine le_trans ?_ (add_le_add v u)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have y : predicted (singleEntry L a c) (fullPair L a c) i j = f j - g j := by
    dsimp only [f,g,A,B]
    have f₀ (X Z : Series (Var M m)) :
        entry (Slot.key M i j) (X-Z) =
        entry (Slot.key M i j) X - entry (Slot.key M i j) Z := map_sub (projection _) _ _
    rw [f₀,
      block_entry,touch_entry,touch_entry,if_neg (keeps M i j),if_neg (keeps M i j),
      deposit,cut,retain_entry,if_pos (forgets M i j)]
    abel
  rw [y,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (SpatialCost.pos _ _)

#print axioms bill
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

