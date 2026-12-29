import LoopMarkedPairSumApplication
/-!
# Earlier-body and containing-interval incidence prices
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


variable {ι : Type} [Fintype ι] {e : Fin m → Fin n × Color × Color}
    (s : ι → Piece e) (f : ι → ℕ) (x : Fin n) (k : ι) (J : Finset ι)

def paidAt (k : ι) := if x ∈ (s k).body then (s k).cost else 0
def barrierAt (k : ι) := if x ∈ (s k).hull then (s k).cost else 0

def rowLoad (u : ℕ) := ∑ j : ι, if f j = u then paidAt s x j else 0
def totalLoad := ∑ j : ι, ((f j:ℝ) + 1) * barrierAt s x j

omit [Fintype ι] in
lemma paid_nn : 0 ≤ paidAt s x k := by
  unfold paidAt
  split
  exacts [(s k).nn,le_rfl]

omit [Fintype ι] in
lemma barrier_nn : 0 ≤ barrierAt s x k := by
  unfold barrierAt
  split
  exacts [(s k).nn,le_rfl]

lemma earlier :
    ∑ j ∈ Rod.round univ f k, paidAt s x j =
      ∑ u ∈ range (f k + 1), rowLoad s f x u := by
  unfold rowLoad
  rw [sum_comm]
  simp [Rod.round,sum_filter]

lemma self_included : (s k).cost ≤ Rod.impact s k (Rod.round univ f k) := by
  refine single_le_sum (f:=fun i => (s i).cost) (fun j _ => (s j).nn) ?_
  obtain ⟨x,h⟩ := (s k).active
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,le_rfl⟩,
    Finset.not_disjoint_iff.mpr ⟨x,h,(s k).inside h⟩⟩

#print axioms paid_nn
#print axioms barrier_nn
#print axioms earlier
#print axioms self_included
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

