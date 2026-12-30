import WSignalMass
/-!
# Only the full rectangular Gram square survives at second order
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
theorem leading_price {L : ℝ} (nn : 0 ≤ L)
    (z : ∀ u, symmetric (R u) ∧ ∀ j, ∑ i, |R u j i| ≤ L) :
    ‖exchangeSecond g (twins n o) R w - ((3/2 * volumePair
      (mixed (n:=n) (o:=o) R)^2 : ℝ) : ℂ)‖ ≤
      3/2 * (crossSum (twins n o) R w * (h*L)) := by
  rw [ordered_exchange _ _ _ ok (fun u => (z u).1),← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,← mul_sub,abs_mul,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
  exact mul_le_mul_of_nonneg_left (square_error R w ok nn z) (by norm_num)

include ok in
theorem leading {L : ℝ} (nn : 0 ≤ L)
    (z : ∀ u, symmetric (R u) ∧ ∀ j, ∑ i, |R u j i| ≤ L)
    {v : ℂ} {E : ℝ} (b : ‖v - (1 + exchangeSecond g (twins n o) R w)‖ ≤ E) :
    ‖v - (1 + ((3/2 * volumePair (mixed (n:=n) (o:=o) R)^2 : ℝ) : ℂ))‖ ≤
      E + 3/2 * (crossSum (twins n o) R w * (h*L)) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add b ?_)
  rw [add_sub_add_left_eq_sub]
  exact leading_price g R w ok nn z

#print axioms leading_price
#print axioms leading
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
