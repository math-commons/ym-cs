import LevelCubeIntegral
/-!
# Transformation of the physical tilt under simultaneous changes of frame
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
def value (W : Comparison.Window l M) (I : Laws (fine l M)) (s : ℝ)
    (V : Field M) (G : Field (fine l M) → ℝ) (f : Frames (fine l M)) (z : ℂ) :=
  Contour.tilt (prior (fine l M)) (weight W s I V) (Spread.raw G f) z

def align (g : Frames M) (f : Frames (fine l M)) := f * (Slice.expand l M g)⁻¹

lemma align_shift (U : Field (fine l M)) (f : Frames (fine l M)) (g : Frames M) :
    Spread.aligned (align g f) (rotate (Slice.expand l M g) U) = Spread.aligned f U := by
  rw [Spread.aligned,Comparison.Window.covariance,corners_expand,Combined.Axial.rotate_both,
    align,inv_mul_cancel_right,Spread.aligned]

theorem turn (h : Measurable G) (inv : Slice.Admitted I.a)
    (W : Comparison.Window l M) (s : ℝ) (V : Field M) (g : Frames M)
    (f : Frames (fine l M)) (z : ℂ) :
    value W I s (rotate g V) G (align g f) z = value W I s V G f z := by
  have mm : Measurable (fun U => (weight W s I (rotate g V) U : ℂ) *
      Complex.exp (z * (Spread.raw G (align g f) U : ℂ))) := by
    have p : Measurable (weight W s I (rotate g V)) :=
      ((W.cut.measK s).comp (measurable_id.prodMk measurable_const)).mul inv.meas.norm
    have q : Measurable (Spread.raw G (align g f)) :=
      h.comp (aligned_cont _).measurable
    exact (Complex.continuous_ofReal.measurable.comp p).mul (Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.continuous_ofReal.measurable.comp q)))
  unfold value Contour.tilt
  rw [change_variables (Slice.expand l M g) mm]
  apply integral_congr_ae
  exact ae_of_all _ fun U => by simp only [weight,W.rotate_K,inv.inv,Spread.raw,align_shift]

#print axioms align_shift
#print axioms turn

end CubeTest

end YMCS.Level.PureGuard
