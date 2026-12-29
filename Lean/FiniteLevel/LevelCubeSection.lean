import LevelIncomeOrigin
/-!
# Exact tree integration for weights defined only on the chosen section
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
namespace CubeTest
open YMCS.Ward.Path YMCS.HighForm.Series YMCS.Level.Noise
open YMCS.Contour YMCS.LatticePaths
open Comparison.Window Spread
variable {l : ℕ+} {M : Shape} {W : Comparison.Window l M}
  {β s r t δ a q h R ρ : ℝ} {G : Field (fine l M) → ℝ} {F : Field (fine l M) → ℂ}
  {I : Laws (fine l M)} {V : Field M} {Y : Field (fine l M)} {f : Frames (fine l M)}
  {A : Field (fine l M) → ℝ} {Z : Form (Slice.bare l M 1 A V Y)}
  {ν : Measure Colour.Triple} [ν.IsAddHaarMeasure]
theorem section_eq (h : Measurable F) (W : Comparison.Window l M) (s : ℝ) (V : Field M) :
    W.cut.applyK s (F ∘ Vacuum.project l M) V =
      ∫ z in W.fiber V, kernel l M s (restore l M z) V • F (restore l M z)
        ∂law (Free l M) := by
  let f := fun z => kernel l M s (restore l M z) V • F (restore l M z)
  have m : Measurable f := ((meas_kernel l M s).comp
    ((measurable_restore l M).prodMk measurable_const)).smul
      (h.comp (measurable_restore _ _))
  have a := (m.indicator (W.measurable_fiber V)).aestronglyMeasurable
    (μ := Measure.map (takeFree l M) (prior (fine l M)))
  have e := integral_map (free_law l M).measurable.aemeasurable a
  rw [(free_law l M).map_eq,integral_indicator (W.measurable_fiber V)] at e
  rw [Cut.applyK,show (fun z => kernel l M s (restore l M z) V • F (restore l M z)) = f
    from rfl,e]
  apply integral_congr_ae
  exact Eventually.of_forall fun U => by
    simp only [Set.indicator,Comparison.Window.fiber,Set.mem_setOf_eq,f,restored,
      Cut.K,Comparison.Window.cut,kernel,same_prediction,Function.comp_apply]
    split <;> simp

#print axioms section_eq

end CubeTest

end YMCS.Level.PureGuard
