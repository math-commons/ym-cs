import LevelSlopeVertices
/-!
# Direct two-sided estimate of the conditioned relative kernel
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
namespace Slope
open YMCS.Ward.Path YMCS.HighForm.Series YMCS.Level.Noise
open YMCS.Contour YMCS.LatticePaths
open Comparison.Window Spread Quantity
variable {ε b : ℝ}
variable {l : ℕ+} {M : Shape} {W : Comparison.Window l M}
  {β s r t δ a q h R ρ : ℝ} {G : Field (fine l M) → ℝ} {F : Field (fine l M) → ℂ}
  {I : Laws (fine l M)} {V : Field M} {Y : Field (fine l M)} {f : Frames (fine l M)}
  {A : Field (fine l M) → ℝ} {Z : Form (Slice.bare l M 1 A V Y)}
  {ν : Measure Colour.Triple} [ν.IsAddHaarMeasure]
open Vacuum.Angular
variable {P : Modes l M → ℂ} {X : Modes l M}
  {E : Branch l M β 1 A} {g : Frames M}
  {c : ℂ}
theorem base (hr : 0 < r)
    (log : ∀ X ∈ Comparison.Window.balls l M r, varying Z F t X = Complex.exp (P X)) :
    F Y ≠ 0 ∧ Complex.exp (P 0) = 1 := by
  have v := log 0 (CubeTest.cube_zero l M hr)
  have nz : F Y ≠ 0 := by
    intro y
    exact Complex.exp_ne_zero (P 0) (by rw [← v]; simp [varying,y])
  refine ⟨nz,?_⟩
  rw [← v]
  simp only [varying,offset_zero,show (0 : Space2 l M).ofLp = 0 from rfl,Slice.still]
  simp [div_self nz,haarSin,restoreGaussian]

theorem conditioned (ν : Measure Colour.Triple) [ν.IsAddHaarMeasure]
    (h : Source.Budget ε) (hr : 0 < r) (rep : Quantity.Linear ε r b P)
    (log : ∀ X ∈ Comparison.Window.balls l M r, varying Z F t X = Complex.exp (P X)) :
    F Y ≠ 0 ∧ Quantity.Within (Quantity.loss l M b) (relative ν Z t r F) := by
  obtain ⟨u,v⟩ := base hr log
  refine ⟨u,?_⟩
  have j : relative ν Z t r F = CubeTest.part ν r P Complex.I := by
    rw [relative,CubeTest.part]
    apply integral_congr_ae
    filter_upwards [CubeTest.almost_all (l:=l) (M:=M) ν hr] with X hx
    rw [YMCS.SignedCover.TiltDisk.rotate_I,log X hx]
  rw [j]
  exact Quantity.control ν h hr (by simpa only [YMCS.SignedCover.TiltDisk.rotate_I] using rep)
    (by rwa [YMCS.SignedCover.TiltDisk.rotate_I])

#print axioms base
#print axioms conditioned

end Slope

end YMCS.Level.PureGuard
