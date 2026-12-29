import LevelCubeActive
/-!
# The zero-free test in a single physical coordinate system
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
def NoZeros (ν : Measure Colour.Triple) (Z : Form (Slice.bare l M 1 A V Y))
    (I : Laws (fine l M)) (t r R : ℝ) :=
  ∃ P, FormLog Z I t r P ∧ ∀ z ∈ Metric.ball (0:ℂ) (2*R), part ν r P z ≠ 0

theorem to_value (j : Identifies W Z t r) (p : 0 < t) (d : 0 < r)
    (inv : Slice.Admitted I.a) (live : Orbit.Live I G ρ)
    (fits : FitsFrame W V f (heat 1 t) ρ) (nz : NoZeros ν Z I t r R)
    {z : ℂ} (hz : z ∈ Metric.ball (0:ℂ) (2*R)) :
    value W I (heat 1 t) V G f z ≠ 0 := by
  obtain ⟨P,j₀,np⟩ := nz
  obtain ⟨⟨meas,c,nc,h⟩,n,cont⟩ := live
  have hc : c ≠ 0 := norm_ne_zero_iff.mp (by rw [nc]; exact one_ne_zero)
  have sm (X) (hx : X ∈ Comparison.Window.balls l M r) := fits.box j hx
  have y := sm _ (cube_zero l M d)
  rw [at_zero] at y
  have a := n _ y
  rw [inv.inv] at a
  have ty : twist I G f z Y ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr a)) (Complex.exp_ne_zero _)
  have tt (X) (hx : X ∈ Comparison.Window.balls l M r) :
      twist I G f Complex.I (displaced Z t X) = c * I.a (displaced Z t X) := by
    have e := h _ (sm X hx)
    rw [inv.inv] at e
    exact e
  rw [value_eq inv,ratio ν j p d (twist_meas inv meas f z) ty,
    factor ν j d j₀ hc tt cont sm]
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (common_pos Z ν p d).ne') ty) (mul_ne_zero (np z hz) (Complex.exp_ne_zero _))

#print axioms to_value

end CubeTest

end YMCS.Level.PureGuard
