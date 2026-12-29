import LoopMarkedBaseMatrix
/-!
# Terminal special-unitary matrices give the required hereditary base bound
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


variable {d : ℕ+} (g : Fin m ≃ Fin (4*n) × Fin d.val)
    (i j : Fin n) (D : Fin n → Block) (y : ℝ)
    (p : Panel.Rule n)
variable {h : ℕ}
    (R : Fin h → MatrixAt n) (w : ∀ i j : Fin n, Choice p i j)
variable (x : Fin n) (u : Fin h) (k : Item n h)
open Rod
open NormedSpace
variable (P : Finset (Item n h)) (U : Finset (Fin m))

variable (a : ∀ i, ‖D i‖ ≤ 1)

include a in
lemma sliced (i : Fin n) : ‖present D P i‖ ≤ 1 := by
  rw [present]
  split
  · exact a i
  simp

include a in
theorem seed :
    Initial p (stock g D p R w) univ (sheet n h) d level := by
  refine ⟨subset_univ _,(fun k e => (sheet_iff k).mp e),
    (fun k _ e => (sheet_iff k).mpr e),?_⟩
  intro Q f U
  rw [state_at _ _ _ _ _ _ _ f]
  exact Panel.weighted_norm _ _ _ _ _ (sliced _ _ a)

#print axioms sliced
#print axioms seed
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

