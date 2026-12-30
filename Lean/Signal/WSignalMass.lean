import WSignalMatrix
/-!
# Gram mass and the vanishing exclusion error at physical time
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

include ok in
theorem mixed_mass (s : ∀ u, symmetric (R u)) :
    (∑ i : Fin n, ∑ j : Fin o, |mixed R i j|) ≤ crossSum (twins n o) R w / 2 := by
  rw [residue_halves _ R w ok s,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine (sum_le_sum (fun i _ => sum_le_sum (fun j _ => abs_sum_le_sum_abs
    (fun u => R u (Fin.castAdd o i) (Fin.natAdd n j)) univ))).trans ?_
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun u i =>
    ∑ j, |R u (Fin.castAdd o i) (Fin.natAdd n j)|)]
  exact sum_le_sum fun i _ => (sum_comm (f:=fun j u =>
    |R u (Fin.castAdd o i) (Fin.natAdd n j)|)).le

include ok in
theorem gram_bound (s : ∀ u, symmetric (R u)) :
    |volumePair (mixed (n:=n) (o:=o) R)| ≤ crossSum (twins n o) R w / 2 :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)).trans
    (mixed_mass R w ok s))

include ok in
theorem square_error {L : ℝ} (nn : 0 ≤ L)
    (z : ∀ u, symmetric (R u) ∧ ∀ j, ∑ i, |R u j i| ≤ L) :
    |ordered (mixed (n:=n) (o:=o) R) - volumePair (mixed (n:=n) (o:=o) R)^2| ≤
      crossSum (twins n o) R w * (h*L) := by
  refine (ordered_error _ (rows_mixed R z) (cols_mixed R z)).trans
    ((mul_le_mul_of_nonneg_right (mixed_mass R w ok (fun u => (z u).1)) (by positivity)).trans ?_)
  exact le_of_eq (by ring)

#print axioms mixed_mass
#print axioms gram_bound
#print axioms square_error
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
