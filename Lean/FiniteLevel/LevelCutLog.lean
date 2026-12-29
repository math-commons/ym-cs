import LevelCutSlope
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
/-!
# Logarithmic Jacobian for the interior translation
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Cut
open YMCS.Contour
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {C η r : ℝ}
variable {j : E →L[ℝ] F} {u v : E} {hr : 0 < r}
def logJ (p : Shift E F) (x : E) := Complex.log (1+p.slope x)

omit [FiniteDimensional ℝ E] in
lemma measurable_logJ [MeasurableSpace E] [BorelSpace E] (p : Shift E F) :
    Measurable (logJ p) :=
  Complex.measurable_log.comp (continuous_const.add p.contSlope).measurable

lemma small_log (j : E →L[ℝ] F) (hr : 0 < r) (cap : Bounded E C)
    (tiny : size u v ≤ η*r) (small : C*η ≤ 1/2) (x : E) :
    ‖logJ (shift j u v hr) x‖ ≤ (3/2)*(C*η) ∧
    Complex.exp (logJ (shift j u v hr) x) = 1 + (shift j u v hr).slope x := by
  have h := slope j hr cap tiny x
  refine ⟨(Complex.norm_log_one_add_half_le_self (h.trans small)).trans
    (mul_le_mul_of_nonneg_left h (by norm_num)),Complex.exp_log ?_⟩
  intro e
  have y := eq_neg_of_add_eq_zero_left e
  have hh := congrArg norm y
  simp only [norm_one,norm_neg] at hh
  linarith

#print axioms small_log
#print axioms measurable_logJ

end Cut

end YMCS.Level.PureGuard
