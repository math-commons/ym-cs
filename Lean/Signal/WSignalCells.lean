import WSignalPairColor
/-!
# Reduction to the rectangular block of cross-covariances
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

include ok in
lemma two_cells {G : Type} [AddCommMonoid G]
    (f : Fin (n+o) → Fin (n+o) → G) (sym : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, if (w i j).claimed then 0 else f i j) =
    (∑ i, ∑ j, f (Fin.castAdd o i) (Fin.natAdd n j)) +
    (∑ i, ∑ j, f (Fin.castAdd o i) (Fin.natAdd n j)) := by
  unfold Within at ok
  have no (i : Fin n) : ¬ n ≤ i.val := not_le.mpr i.isLt
  simp [Fin.sum_univ_add,ok,sameHalf,no]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl fun _ _ => sym _ _)

lemma cross_comm (e : Fin m → Fin n × Color × Color)
    (i j : Fin n) (x : ℝ) : cross e i j x = cross e j i x := by
  rw [separated,separated]
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

include ok in
theorem residue_halves (s : ∀ u, symmetric (R u)) :
    crossSum p R w = 2 * ∑ u, ∑ i, ∑ j, |R u (Fin.castAdd o i) (Fin.natAdd n j)| := by
  rw [crossSum,mul_sum]
  apply sum_congr rfl
  intro u _
  rw [two_mul]
  exact two_cells p w ok (fun i j => |R u i j|) (fun i j => congrArg abs (s u i j))

#print axioms two_cells
#print axioms cross_comm
#print axioms residue_halves
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
