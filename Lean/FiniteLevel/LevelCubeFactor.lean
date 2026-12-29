import LevelCubeDisk
import TiltSpin
/-!
# Gauge independent relative partition on the conditioned product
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
variable {P : Modes l M → ℂ} {X : Modes l M}
  {E : Branch l M β 1 A} {g : Frames M}
  {c : ℂ}
def part (ν : Measure Colour.Triple) (r : ℝ) (P : Modes l M → ℂ) (z : ℂ) :=
  ∫ X, Complex.exp (YMCS.SignedCover.TiltDisk.rotate z (P X)) ∂Conditioned.product ν r

theorem factor (ν : Measure Colour.Triple) [ν.IsAddHaarMeasure]
    (j : Identifies W Z t r) (hr : 0 < r)
    (log : FormLog Z I t r P) (hc : c ≠ 0)
    (ht : ∀ X ∈ Comparison.Window.balls l M r,
      twist I G f Complex.I (displaced Z t X) = c * I.a (displaced Z t X))
    (ct : ContinuousOn G {U | Small ρ U}) (small : ∀ X ∈ Comparison.Window.balls l M r,
      Small ρ (rotate f (displaced Z t X))) (z : ℂ) :
    relative ν Z t r (twist I G f z) =
      part ν r P z * Complex.exp (-(z*((P 0).im : ℂ))) := by
  rw [relative,part,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [almost_all (l:=l) (M:=M) ν hr] with X hx
  rw [varying_twist,phase j hr log hc ht ct small hx,log.2 X hx,Complex.norm_exp,
    Complex.ofReal_exp,Complex.ofReal_sub,mul_sub,← Complex.exp_add,← Complex.exp_add,
    YMCS.SignedCover.TiltDisk.rotate]
  congr 1
  ring

#print axioms factor

end CubeTest

end YMCS.Level.PureGuard
