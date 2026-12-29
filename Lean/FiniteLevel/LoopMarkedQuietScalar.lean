import LoopMarkedQuietBounds
/-!
# Combine the traceless activity loss with the analytic remainder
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


def firstError (D Y M : ℝ) := D + Y*(D+2*Y+4*M)

def priceError (D Y M A : ℝ) := (firstError D Y M+A) * Real.exp (D+2*Y+A)

lemma first_nonneg {D Y M : ℝ} (d : 0 ≤ D) (y : 0 ≤ Y) (m : 0 ≤ M) :
    0 ≤ firstError D Y M := by unfold firstError; positivity

lemma price_error {D Y M A t : ℝ} (d : 0 ≤ D) (y : 0 ≤ Y) (m : 0 ≤ M) (a : 0 ≤ A)
    (h : t ≤ D+2*Y) :
    (firstError D Y M + (Real.exp A-1)) * Real.exp t ≤ priceError D Y M A := by
  have x := first_nonneg d y m
  have z := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr a) x
  have r := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-A)) (Real.exp_pos A).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at r
  rw [priceError,Real.exp_add,mul_comm (Real.exp (D+2*Y)),← mul_assoc]
  have p : firstError D Y M + (Real.exp A-1) ≤
      (firstError D Y M+A)*Real.exp A := by linarith only [z,r]
  exact mul_le_mul p (Real.exp_le_exp.mpr h) (Real.exp_pos _).le (by positivity)

#print axioms first_nonneg
#print axioms price_error
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

