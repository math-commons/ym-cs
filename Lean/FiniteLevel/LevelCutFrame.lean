import LevelCutEdge
import LevelCutLog
import Mathlib.Analysis.Analytic.Basic
/-!
# Complex Gaussian frames and their displaced real increments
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
structure Frame (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] where
  inc : E →L[ℝ] F
  short : ∀ x, ‖inc x‖ ≤ ‖x‖
  g : F → ℂ
  entire : ∀ y, AnalyticAt ℂ g y
  real : ∀ x, g (inc x) = ((‖x‖^2/2 : ℝ) : ℂ)
  diff : ∀ y w, ‖g y - g w‖ ≤ 2 * (‖y‖ + ‖w‖) * ‖y - w‖

variable (B : Frame E F)

theorem length (hr : 0 < r) (tiny : size u v ≤ η*r) (lim : η ≤ 1/2) (x : E) :
    ‖offset (shift B.inc u v hr) x‖ ≤ 2*‖x‖ := by
  have a := close hr B.short tiny x
  have b := B.short x
  exact (norm_le_norm_sub_add _ (B.inc x)).trans (by nlinarith [norm_nonneg x])

def fee (B : Frame E F) (p : Shift E F) (x : E) :=
  B.g (B.inc x) - B.g (offset p x) + logJ p x

omit [FiniteDimensional ℝ E] in
lemma continuous_offset (p : Shift E F) : Continuous (offset p) :=
  (p.contMotion.comp (continuous_const.prodMk continuous_id)).sub continuous_const

omit [FiniteDimensional ℝ E] in
lemma measurable_fee [MeasurableSpace E] [BorelSpace E] (p : Shift E F) :
    Measurable (fee B p) := by
  have c : Continuous B.g := continuous_iff_continuousAt.mpr fun x => (B.entire x).continuousAt
  exact ((c.comp B.inc.continuous).sub (c.comp (continuous_offset p))).measurable.add
    (measurable_logJ p)

#print axioms length
#print axioms measurable_fee

end Cut

end YMCS.Level.PureGuard
