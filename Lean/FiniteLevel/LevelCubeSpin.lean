import LevelCubeRatio
/-!
# The tilted relative integrand separates into modulus and phase change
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
def diff (Z : Form (Slice.bare l M 1 A V Y)) (G : Field (fine l M) → ℝ)
    (f : Frames (fine l M)) (t : ℝ) (X : Modes l M) :=
  G (rotate f (displaced Z t X)) - G (rotate f Y)

theorem varying_twist (Z : Form (Slice.bare l M 1 A V Y)) (I : Laws (fine l M))
    (G : Field (fine l M) → ℝ) (f : Frames (fine l M)) (t : ℝ) (X : Modes l M) (z : ℂ) :
    varying Z (twist I G f z) t X =
      (‖varying Z I.a t X‖:ℂ)*Complex.exp (z * (diff Z G f t X : ℂ)) := by
  have e : 0 ≤ haarSin (offset Z t X) := prod_nonneg (fun _ _ => sq_nonneg _)
  have h : 0 ≤ restoreGaussian X := (exp_pos _).le
  simp only [varying,twist,diff,displaced,Complex.ofReal_sub,mul_sub,Complex.exp_sub,
    norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg e,abs_of_nonneg h,
    abs_of_nonneg (exp_pos _).le,Complex.ofReal_mul,Complex.ofReal_div]
  rw [mul_div_mul_comm]
  ring

lemma at_zero (Z : Form (Slice.bare l M 1 A V Y)) (t : ℝ) : displaced Z t 0 = Y := by
  rw [displaced,offset_zero,show (0 : Space2 l M).ofLp = 0 from rfl,Slice.still]

theorem twisted_phase (Z : Form (Slice.bare l M 1 A V Y)) (t : ℝ) (X : Modes l M)
    {c : ℂ} (hc : c ≠ 0)
    (a : twist I G f Complex.I (displaced Z t X) = c * I.a (displaced Z t X))
    (b : twist I G f Complex.I Y = c * I.a Y) :
    (‖varying Z I.a t X‖:ℂ) * Complex.exp (Complex.I * (diff Z G f t X : ℂ)) =
      varying Z I.a t X := by
  rw [← varying_twist]
  unfold displaced at a
  simp only [varying,a,b,mul_div_mul_left _ _ hc]

#print axioms varying_twist
#print axioms twisted_phase

end CubeTest

end YMCS.Level.PureGuard
