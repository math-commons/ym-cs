import LoopMarkedQuietTrace
/-!
# Two normalized traces kill either orientation of a cross coupling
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


abbrev twoTrace (n m : ℕ) := (Panel.ordinary n).combine (Panel.ordinary m)

variable (i j : Fin (n+m)) (a : Axis)
    {d : ℕ+} (g : Fin r ≃ Fin (4*(n+m)) × Fin d.val)
    (w : ∀ i j, Choice (twoTrace n m) i j)

lemma apart_trace (u : ¬ sameHalf n i j) :
    put i (pinned j 1 (generator a)) (twoTrace n m) (generator a) = 0 := by
  cases i using Fin.addCases with
  | left i =>
    cases j using Fin.addCases with
    | left j => simp [sameHalf,i.isLt,j.isLt] at u
    | right j => exact separate_halves a i j
  | right i =>
    cases j using Fin.addCases with
    | right j => simp [sameHalf] at u
    | left j =>
      rw [pins_commute _ _ _ _ _ _ (separated_fin j i)]
      exact separate_halves a j i

lemma empty_test (e : Fin r → Fin n × Color × Color) : Ink.test e ∅ 1 = 1 := by
  funext i
  exact pin_unit e i ∅ (by simp [footprint])

lemma empty_read (p : Panel.Rule n) {e : Fin r → Fin n × Color × Color} (a : ℂ)
    (F : Series (Fin r)) :
    Panel.decode p a e 1 F = Rod.node p a e ∅ F := by
  rw [Rod.exact_node,Square.key_empty,
    show (atom (0:Fin r →₀ ℕ) 1 : Series (Fin r)) = 1 by
      rw [atom,← AddMonoidAlgebra.one_def,UniformSpace.Completion.coe_one],one_mul]

#print axioms apart_trace
#print axioms empty_test
#print axioms empty_read
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

