import LevelCubeSection
/-!
# Change of variables for measurable phase tilts on the tree section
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
open Vacuum.Angular
def integrate (ν : Measure Colour.Triple) (Z : Form (Slice.bare l M 1 A V Y))
    (s t r : ℝ) (F : Field (fine l M) → ℂ) :=
  ∫ X, restoreGaussian X •
      (haarSin (offset Z t X) • (Slice.kernel l M s (displaced Z t X) V • F (displaced Z t X)))
        ∂Conditioned.product ν r

theorem integral (ν : Measure Colour.Triple) [ν.IsAddHaarMeasure]
    (j : Identifies W Z t r) (p : 0 < t) (d : 0 < r) (h : Measurable F) (s : ℝ) :
    W.cut.applyK s (F ∘ Vacuum.project l M) V =
      stationaryFactor ν Z t r • integrate ν Z s t r F := by
  have c : Set.MapsTo (whiten Z t) (balls l M r) (rectangle (Free l M)) := by
    intro X hx i _
    rw [zone,Metric.mem_closedBall,dist_zero_right]
    exact j.small X hx i
  have m : Measurable (fun z => Slice.kernel l M s (restore l M z) V • F (restore l M z)) :=
    ((meas_kernel l M s).comp ((measurable_restore l M).prodMk measurable_const)).smul
      (h.comp (measurable_restore _ _))
  rw [CubeTest.section_eq h,j.same,linear_change ν _ _ (whiten_inj Z p) (compact_balls _ _ _) c m,
    whiten_det Z p,remove_gaussian ν d,stationaryFactor]
  simp only [j.restore_eq,mul_smul]
  rfl

#print axioms integral

end CubeTest

end YMCS.Level.PureGuard
