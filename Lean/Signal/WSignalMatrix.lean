import WSignalErase
/-!
# Compressed row and column bounds for the common Gram series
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
    (R : Fin h → MatrixAt (n+o))
    (w : ∀ i j : Fin (n+o), Choice (twins n o) i j) (ok : Within (n:=n) (o:=o) w)

variable (A : Fin n → Fin o → ℝ)

variable {L : ℝ} (z : ∀ u, symmetric (R u) ∧ ∀ j, ∑ i, |R u j i| ≤ L)

include z in
lemma rows_mixed (i : Fin n) :
    ∑ j : Fin o, |mixed R i j| ≤ h*L := by
  have c (u : Fin h) : ∑ j, |R u (Fin.castAdd o i) (Fin.natAdd n j)| ≤ L := by
    have y := (z u).2 (Fin.castAdd o i)
    rw [Fin.sum_univ_add] at y
    exact (le_add_of_nonneg_left (sum_nonneg fun _ _ => abs_nonneg _)).trans y
  refine (sum_le_sum (fun j _ => abs_sum_le_sum_abs (fun u =>
    R u (Fin.castAdd o i) (Fin.natAdd n j)) univ)).trans ?_
  rw [sum_comm]
  simpa using sum_le_sum (s:=univ) fun u _ => c u

include z in
lemma cols_mixed (j : Fin o) :
    ∑ i : Fin n, |mixed R i j| ≤ h*L := by
  have c (u : Fin h) : ∑ i, |R u (Fin.castAdd o i) (Fin.natAdd n j)| ≤ L := by
    have y := (z u).2 (Fin.natAdd n j)
    rw [Fin.sum_univ_add] at y
    simp_rw [show ∀ i, R u (Fin.castAdd o i) (Fin.natAdd n j) =
      R u (Fin.natAdd n j) (Fin.castAdd o i) from fun i => (z u).1 _ _]
    exact (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)).trans y
  refine (sum_le_sum (fun i _ => abs_sum_le_sum_abs (fun u =>
    R u (Fin.castAdd o i) (Fin.natAdd n j)) univ)).trans ?_
  rw [sum_comm]
  simpa using sum_le_sum (s:=univ) fun u _ => c u

#print axioms rows_mixed
#print axioms cols_mixed
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
