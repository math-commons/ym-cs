import WSignalParse
import WSignalCells
/-!
# All time layers contract into a single rectangular Gram block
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
variable {m n o h : ℕ} {d : ℕ+}
    (g : Fin m ≃ Fin (4*(n+o)) × Fin d.val)
    (p : Panel.Rule (n+o)) (R : Fin h → MatrixAt (n+o))
    (w : ∀ i j : Fin (n+o), Choice p i j) (ok : Within (n:=n) (o:=o) w)

def mixed (i : Fin n) (j : Fin o) :=
  ∑ u, R u (Fin.castAdd o i) (Fin.natAdd n j)

def halfSeries (A : Fin n → Fin o → ℝ) :=
  ∑ i, ∑ j, cross (Panel.labels g) (Fin.castAdd o i) (Fin.natAdd n j) (A i j)

include ok in
theorem together (s : ∀ u, symmetric (R u)) :
    exchangeSeries g p R w = halfSeries g (mixed (n:=n) (o:=o) R) +
      halfSeries g (mixed (n:=n) (o:=o) R) := by
  rw [exchange_unfolded]
  have eq (u : Fin h) := two_cells p w ok
    (fun i j => cross (Panel.labels g) i j (R u i j))
    (fun i j => by rw [cross_comm,s u i j])
  simp_rw [eq,sum_add_distrib]
  congr 1 <;> rw [sum_comm] <;> apply sum_congr rfl <;> intro i _ <;>
    rw [sum_comm] <;> simp_rw [cross_collect] <;> rfl

#print axioms mixed
#print axioms together
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
