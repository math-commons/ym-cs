import LevelCubeIntegral
/-!
# Connected support and continuity of the physical coordinate map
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
lemma cont_restore (l : ℕ+) (M : Shape) : Continuous (restore l M) := by
  refine continuous_pi fun e => ?_
  by_cases h : marked l M e
  · have w : (fun x => restore l M x e) = fun _ => 1 := funext fun x =>
      fixed_value 1 x ⟨e,h⟩
    rw [w]
    exact continuous_const
  have w : (fun x => restore l M x e) = fun x => x ⟨e,h⟩ := funext fun x =>
    free_value 1 x ⟨e,h⟩
  rw [w]
  exact continuous_apply _

lemma cont_displaced (j : Identifies W Z t r) :
    Continuous (displaced Z t) := by
  have eq := funext j.restore_eq
  rw [← eq]
  exact (cont_restore l M).comp ((exp_cont _).comp
    (whiten Z t).continuous_of_finiteDimensional)

lemma connected (l : ℕ+) (M : Shape) (r : ℝ) : IsPreconnected (balls l M r) := by
  rw [balls_pi]
  exact (convex_pi fun _ _ => convex_closedBall _ _).isPreconnected

lemma almost_all (ν : Measure Colour.Triple) [ν.IsAddHaarMeasure] (hp : 0 < r) :
    ∀ᵐ X ∂Conditioned.product ν r, X ∈ Comparison.Window.balls l M r := by
  filter_upwards [(YMCS.Gibbs.cube (I:=Free l M) ν hp).full] with X hX i
  simpa using hX i

#print axioms connected
#print axioms almost_all
#print axioms cont_displaced

end CubeTest

end YMCS.Level.PureGuard
