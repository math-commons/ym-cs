import LevelRadialEnd
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Probability.Moments.ComplexMGF
/-!
# Half-plane control for a normalized logarithm
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
namespace ZeroFree
open Metric
variable {R B D a c : ℝ} {F T : ℂ → ℂ} {z w : ℂ}
lemma away (hB : 0 < B) (hz : z.re ≤ B) : (2*B:ℂ)-z ≠ 0 := by
  intro e
  have d := congrArg Complex.re (sub_eq_zero.mp e)
  simp at d
  linarith

lemma ratio (hB : 0 < B) (hz : z.re ≤ B) : ‖z / (2*B-z)‖ ≤ 1 := by
  rw [norm_div,div_le_one (norm_pos_iff.mpr (away hB hz))]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.normSq_apply]
  simp
  nlinarith

#print axioms ratio

end ZeroFree

end YMCS.Level.PureGuard
