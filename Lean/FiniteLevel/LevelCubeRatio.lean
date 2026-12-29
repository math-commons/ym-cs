import LevelCubeShape
import LevelCubeTilt
/-!
# Relative form of the exact tilted integral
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
def twist (I : Laws (fine l M)) (G : Field (fine l M) → ℝ) (f : Frames (fine l M))
    (z : ℂ) (U : Field (fine l M)) :=
  (‖I.a U‖:ℂ)*Complex.exp (z*(G (rotate f U):ℂ))

lemma twist_meas (inv : Slice.Admitted I.a) (h : Measurable G)
    (f : Frames (fine l M)) (z : ℂ) : Measurable (twist I G f z) := by
  have c : Continuous (rotate f) := continuous_pi fun e =>
    (continuous_const.mul (continuous_apply _)).mul continuous_const
  exact (Complex.continuous_ofReal.measurable.comp inv.meas.norm).mul
    (Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (h.comp c.measurable))))

lemma value_eq (inv : Slice.Admitted I.a)
    (W : Comparison.Window l M) (s : ℝ) (V : Field M) (G : Field (fine l M) → ℝ)
    (f : Frames (fine l M)) (z : ℂ) :
    value W I s V G f z = W.cut.applyK s (twist I G f z ∘ Vacuum.project l M) V := by
  unfold value Contour.tilt Cut.applyK
  apply integral_congr_ae
  refine ae_of_all _ fun U => ?_
  change ((W.cut.K s U V * ‖I.a U‖ : ℝ):ℂ) * _ = W.cut.K s U V • twist I G f z _
  rw [twist,Vacuum.project,inv.inv,Complex.ofReal_mul,Complex.real_smul,mul_assoc]
  rfl

theorem ratio (ν : Measure Colour.Triple) [ν.IsAddHaarMeasure]
    (j : Identifies W Z t r) (p : 0 < t) (d : 0 < r) (h : Measurable F) (u : F Y ≠ 0) :
    W.cut.applyK (heat 1 t) (F ∘ Vacuum.project l M) V =
      (Comparison.common ν Z t r : ℂ) * F Y * relative ν Z t r F := by
  rw [CubeTest.integral ν j p d h,relative,integrate,← integral_const_mul,← integral_smul]
  apply integral_congr_ae
  refine ae_of_all _ fun X => ?_
  dsimp only
  rw [center_ratio Y (displaced Z t X) V 1 t]
  simp only [Comparison.common,varying,displaced,Complex.real_smul,Complex.ofReal_mul]
  field_simp

#print axioms value_eq
#print axioms ratio

end CubeTest

end YMCS.Level.PureGuard
