import LevelCubeFactor
/-!
# Pointwise activity throughout the closed ball and agreement of gauges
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
lemma active (j : Identifies W Z t r) (s : ℝ) (hx : X ∈ Comparison.Window.balls l M r) :
    W.cut.K s (displaced Z t X) V ≠ 0 := by
  have b : OnTree l M (displaced Z t X) := raw_tree j.tree _
  simp only [Cut.K,Comparison.Window.cut,fixes b,Set.indicator_of_mem (fiber_enter j hx),mul_one]
  exact (positive_kernel s _ _).ne'

def FitsFrame (W : Comparison.Window l M) (V : Field M) (f : Frames (fine l M)) (s ρ : ℝ) :=
  ∀ U, W.cut.K s U V ≠ 0 → Small ρ (Spread.aligned f U)

lemma FitsFrame.box (ok : FitsFrame W V f s ρ) (j : Identifies W Z t r)
    (hx : X ∈ Comparison.Window.balls l M r) :
    Small ρ (rotate f (displaced Z t X)) := by
  have b : OnTree l M (displaced Z t X) := raw_tree j.tree _
  simpa only [Spread.aligned,fixes b] using ok _ (active j s hx)

lemma FitsFrame.turn (ok : FitsFrame W V f s ρ) (g : Frames M) :
    FitsFrame W (rotate g V) (align g f) s ρ := by
  intro U h
  let Y := rotate (Slice.expand l M g)⁻¹ U
  have e : rotate (Slice.expand l M g) Y = U := by
    unfold Y
    rw [Combined.Axial.rotate_both,mul_inv_cancel,Combined.Axial.neutral]
  rw [← e,W.rotate_K] at h
  rw [← e,align_shift]
  exact ok _ h

#print axioms FitsFrame.box
#print axioms FitsFrame.turn

end CubeTest

end YMCS.Level.PureGuard
