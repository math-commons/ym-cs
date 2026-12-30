import WSignalFour
import WSignalSpin
/-!
# Double exchange for two normalized SU(2) traces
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
variable {m n o : ℕ} {d : ℕ+}
    (g : Fin m ≃ Fin (4*(n+o)) × Fin d.val)
    (i k : Fin n) (j r : Fin o) (a b : Axis)

def twins (n o : ℕ) := (Panel.ordinary n).combine (Panel.ordinary o)

lemma low_inj (n o : ℕ) : Function.Injective (Fin.castAdd o : Fin n → Fin (n+o)) :=
  fun i j u => by have k := congrArg Fin.val u; exact Fin.ext k

lemma high_inj (n o : ℕ) : Function.Injective (Fin.natAdd n : Fin o → Fin (n+o)) := by
  intro i j u
  have k := congrArg Fin.val u
  simp only [Fin.val_natAdd] at k
  omega

theorem four_color (u : i ≠ k) (v : j ≠ r) :
    Panel.decode (twins n o) (Panel.factor d) (Panel.labels g) 1
      ((single (Panel.labels g) (Fin.castAdd o i) (generator a) *
        single (Panel.labels g) (Fin.natAdd n j) (generator a)) *
       (single (Panel.labels g) (Fin.castAdd o k) (generator b) *
        single (Panel.labels g) (Fin.natAdd n r) (generator b))) =
    if a=b then 1 else 0 := by
  rw [at_four _ _ _ _ _ _ _ _ _ _ (separated_fin i j) ((low_inj n o).ne u) (separated_fin i r)
    (separated_fin k j).symm ((high_inj n o).ne v) (separated_fin k r)]
  simp only [twins,Panel.Rule.combine,Panel.low,Panel.high,restrict_pin _ _ _ (low_inj n o),
    restrict_pin _ _ _ (high_inj n o),skip_pin _ _ _ (fun i => Ne.symm (separated_fin _ i)),
    skip_pin _ _ _ (fun i => separated_fin i _)]
  change (Panel.ordinary n).fn (pinned i (pinned k 1 _) _) *
    (Panel.ordinary o).fn (pinned j (pinned r 1 _) _) = _
  rw [two_trace _ _ _ _ u,two_trace _ _ _ _ v]
  split <;> simp

#print axioms four_color
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
