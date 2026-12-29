import LoopMarkedRodClear
/-!
# Second-order scalar normalization error for a single discrete activation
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
namespace Rod
open Ink (slot)
open Panel
variable {m n : ℕ}
variable {r : ℕ} {N M : Shape}


variable (X Y c : ℂ) {w L : ℝ}
    (h : ‖X‖ ≤ L) (k : ‖Y‖ ≤ w*L) (g : ‖c‖ ≤ w) (u : ‖c‖ ≤ 1)

include g h k in
lemma plain : ‖Y - c*X‖ ≤ 2*w*L := by
  have z := (norm_mul _ _).le.trans (mul_le_mul g h (norm_nonneg _) ((norm_nonneg _).trans g))
  exact (norm_sub_le _ _).trans ((add_le_add k z).trans (by linarith))

include g h k u in
theorem second :
    ‖Complex.exp (-c) * (X+Y) - X‖ ≤ ‖Y-c*X‖ + 3*‖c‖*w*L := by
  have z : ‖-c‖ ≤ 1 := by rwa [norm_neg]
  have r := Complex.norm_exp_sub_one_sub_id_le z
  rw [norm_neg] at r
  have t := Complex.norm_exp_sub_one_le z
  rw [norm_neg] at t
  have a := (norm_mul _ _).le.trans (mul_le_mul r h (norm_nonneg _) (sq_nonneg _))
  have b := (norm_mul _ _).le.trans (mul_le_mul t k (norm_nonneg _) (by positivity))
  have l := (norm_nonneg _).trans h
  have q : ‖c‖^2*L ≤ ‖c‖*w*L :=
    mul_le_mul_of_nonneg_right ((sq _).le.trans
      (mul_le_mul_of_nonneg_left g (norm_nonneg _))) l
  rw [show Complex.exp (-c) * (X+Y) - X =
    Y-c*X + ((Complex.exp (-c)-1-(-c))*X + (Complex.exp (-c)-1)*Y) by ring]
  exact (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans
    ((add_le_add a b).trans (by linarith only [q]))))

#print axioms plain
#print axioms second
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

