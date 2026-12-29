import LevelCubeSpin
/-!
# A continuous local logarithm gives the phase on the whole real product of balls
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
def FormLog (Z : Form (Slice.bare l M 1 A V Y)) (I : Laws (fine l M)) (t r : ℝ)
    (P : Modes l M → ℂ) :=
  ContinuousOn P (Comparison.Window.balls l M r) ∧
    ∀ X ∈ Comparison.Window.balls l M r, varying Z I.a t X = Complex.exp (P X)

lemma cube_zero (l : ℕ+) (M : Shape) (hr : 0 < r) :
    (0 : Modes l M) ∈ Comparison.Window.balls l M r := fun _ => by simpa using hr.le

lemma exp_shift {u : ℝ} {w a : ℂ} (eq : a = Complex.exp w)
    (h : (‖a‖:ℂ) * Complex.exp (Complex.I * (u:ℂ)) = a) :
    Complex.exp (Complex.I * ((u-w.im:ℝ):ℂ)) = 1 := by
  rw [eq] at h
  have s := SignedInput.constant_phase (c:=1) one_ne_zero w
  simp only [one_mul,norm_one,Complex.ofReal_one,div_one] at s
  have y := mul_left_cancel₀
    (show (‖Complex.exp w‖:ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.mpr (Complex.exp_ne_zero w))
    (h.trans s.symm)
  rw [Complex.ofReal_sub,mul_sub,Complex.exp_sub,y,div_self (Complex.exp_ne_zero _)]

theorem phase (j : Identifies W Z t r) (hr : 0 < r)
    (log : FormLog Z I t r P) (hc : c ≠ 0)
    (ht : ∀ X ∈ Comparison.Window.balls l M r,
      twist I G f Complex.I (displaced Z t X) = c * I.a (displaced Z t X))
    (ct : ContinuousOn G {U | Small ρ U}) (small : ∀ X ∈ Comparison.Window.balls l M r,
      Small ρ (rotate f (displaced Z t X))) (hx : X ∈ Comparison.Window.balls l M r) :
    diff Z G f t X = (P X).im - (P 0).im := by
  have rot : Continuous (rotate f) := continuous_pi fun e =>
    (continuous_const.mul (continuous_apply _)).mul continuous_const
  have cd : ContinuousOn (diff Z G f t) (Comparison.Window.balls l M r) :=
    (ct.comp (rot.comp (cont_displaced j)).continuousOn small).sub continuousOn_const
  have cont := cd.sub (Complex.continuous_im.comp_continuousOn log.1)
  have z := ht _ (cube_zero l M hr)
  rw [at_zero] at z
  have e := Orbit.unique (connected l M r) cont
    (fun x x₀ => exp_shift (log.2 x x₀) (twisted_phase Z t x hc (ht x x₀) z))
    hx (cube_zero l M hr)
  change diff Z G f t X - (P X).im = diff Z G f t 0 - (P 0).im at e
  rw [show diff Z G f t 0 = 0 by rw [diff,at_zero,sub_self]] at e
  linarith only [e]

#print axioms phase

end CubeTest

end YMCS.Level.PureGuard
