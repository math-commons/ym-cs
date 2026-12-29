import LoopMarkedPairSumPieces
/-!
# Balance of every claimed packet, including diagonal and coincident-label cases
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

lemma self_ok : Rod.Balanced p (Panel.factor d) (self g i y) := by
  intro U z
  have k : i ∉ footprint (Panel.labels g) U :=
    disjoint_of_mem _ _ _ z (mem_singleton_self i)
  exact balanced_single i (scalar y) g p U k

variable {p i j} (w : Choice p i j)

lemma couple_ok (h : w.claimed) : Rod.Balanced p (Panel.factor d) (couple g y w) := by
  intro U k
  change Rod.node _ _ _ _ (cross _ i j y) = w.amount y * _
  rw [Choice.amount]
  by_cases u : i = j
  · subst j
    rw [if_neg (by simp),zero_mul,diagonal_zero]
  rw [if_pos ⟨h,u⟩]
  exact balanced_pair i j g p U y w.hull u w.left w.right (w.arc h u) k

lemma couple_rate : ‖(couple g y w).scalar‖ ≤ 3*|y|/2 := by
  change ‖w.amount y‖ ≤ _
  rw [Choice.amount]
  split
  · exact (scalar_norm y).le
  rw [norm_zero]
  positivity

#print axioms self_ok
#print axioms couple_ok
#print axioms couple_rate
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

