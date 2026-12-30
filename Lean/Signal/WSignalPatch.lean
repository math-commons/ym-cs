import WSignalEnergy
/-!
# Accumulating squared source estimates without a depth-dependent loss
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

namespace Signal
lemma patch_cs {a b A B x y : ℝ} (u : 0 ≤ A) (v : 0 ≤ B)
    (s : 0 ≤ x) (t : 0 ≤ y) (h : a^2 ≤ A*x) (g : b^2 ≤ B*y) :
    (a+b)^2 ≤ (A+B)*(x+y) := by
  have ab : (a*b)^2 ≤ (A*x)*(B*y) := by
    rw [mul_pow]
    exact mul_le_mul h g (sq_nonneg _) (mul_nonneg u s)
  have cross : 2*(a*b) ≤ A*y+B*x := by
    have p : 0 ≤ A*y+B*x := by positivity
    by_contra! j
    have e := pow_lt_pow_left₀ j p (by decide : (2:ℕ) ≠ 0)
    nlinarith only [e,ab,sq_nonneg (A*y-B*x)]
  linarith only [h,g,cross]

lemma patch_bound {a b A B x y : ℝ} (u : 0 ≤ A) (v : 0 ≤ B)
    (s : 0 ≤ x) (t : 0 ≤ y) (h : a^2 ≤ A*x) (g : b^2 ≤ B*y) {c : ℝ} (eq : c = a+b) :
    c^2 ≤ (A+B)*(x+y) := eq.symm ▸ patch_cs u v s t h g

#print axioms patch_cs
#print axioms patch_bound
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
