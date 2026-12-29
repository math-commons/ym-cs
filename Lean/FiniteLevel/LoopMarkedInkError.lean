import LoopMarkedInkExp
/-!
# Contraction of the full remainder against an independently estimated leading model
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
namespace Ink
variable {m n : ℕ}

open NormedSpace
variable (e : Fin m ≃ Fin n × Color × Color)
    (D : Fin n → Block) (F : Series (Fin m))

def Controls (F : Series (Fin m)) (B : ℝ) :=
  ∀ Y : Series (Fin m), ‖readout e D (F*Y)‖ ≤ B*‖Y‖

theorem always (b : ∀ i, ‖D i‖ ≤ 1) :
    Controls e D F ‖F‖ :=
  fun Y => (contract e D (F*Y) b).trans (norm_mul_le _ _)

variable {B x y : ℝ} (c : Controls e D F B) (w : 0 ≤ B)
    (G H : Series (Fin m)) (a : ‖G‖ ≤ x) (b : ‖H‖ ≤ y)

include c w a b in
lemma approximate :
    ‖readout e D (F * exp G * exp H) - readout e D (F * exp H)‖ ≤
      B * ((Real.exp x - 1) * Real.exp y) := by
  rw [← map_sub,show F * exp G * exp H - F * exp H =
    F * ((exp G - 1) * exp H) by ring]
  exact (c _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul ((exp_rest _).trans (sub_le_sub (Real.exp_le_exp.mpr a) le_rfl))
      ((exp_norm _).trans (Real.exp_le_exp.mpr b)) (norm_nonneg _)
      (sub_nonneg.mpr (Real.one_le_exp ((norm_nonneg _).trans a))))) w)

include c w a b in
lemma approximate_pure :
    ‖readout e D (F * exp G * exp H) - readout e D F‖ ≤
      B * (Real.exp (x+y) - 1) := by
  rw [← map_sub,mul_assoc,← NormedSpace.exp_add,← mul_sub_one]
  exact (c _).trans (mul_le_mul_of_nonneg_left ((exp_rest _).trans
    (sub_le_sub (Real.exp_le_exp.mpr ((norm_add_le _ _).trans (add_le_add a b))) le_rfl)) w)

#print axioms always
#print axioms approximate
#print axioms approximate_pure
end Ink
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
