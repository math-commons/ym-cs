import LevelTariffControl
/-!
# Carrying the proportional estimate to the unrotated integral
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
namespace Tariff
open Slope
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

variable {x D : ℝ} {k : ℕ}
theorem local_price (ν : Measure Colour.Triple) [ν.IsAddHaarMeasure]
    (h : Source.Budget ε) (pos : 0 < x) (low : x ≤ 1/2) (hr : 0 < r) (rep : Quantity.Linear (x*ε) r b P)
    (log : ∀ X ∈ Comparison.Window.balls l M r, varying Z F t X = Complex.exp (P X)) :
    F Y ≠ 0 ∧ Quantity.Within (Tariff.allowance x l M b) (relative ν Z t r F) := by
  obtain ⟨u,v⟩ := base hr log
  refine ⟨u,?_⟩
  have j : relative ν Z t r F = CubeTest.part ν r P Complex.I := by
    rw [relative,CubeTest.part]
    apply integral_congr_ae
    filter_upwards [CubeTest.almost_all (l:=l) (M:=M) ν hr] with X hx
    rw [YMCS.SignedCover.TiltDisk.rotate_I,log X hx]
  rw [j]
  exact proportional ν h pos low hr (by simpa only [YMCS.SignedCover.TiltDisk.rotate_I] using rep)
    (by rwa [YMCS.SignedCover.TiltDisk.rotate_I])


#print axioms local_price

end Tariff

end YMCS.Level.PureGuard
