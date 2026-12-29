import RectAlign
import RectContinue
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover
variable {N : Shape} {t b c β ε δ : ℝ}
  {P : Field (fine l M) → ℝ} {E : Branch l M β τ P}
  {u : AngleSlot M → ℝ} {W₀ : Comparison.Window l M}
open YMCS.HighForm

def Aligned (a₀ : Rect M N) (O : Op l M) (R₀ : Op l N) :=
  (∀ x, R₀ (a₀.diagonalMap l x) = a₀.diagonalMap l (O x)) ∧
  ∀ g : Translation a₀, ∀ x, R₀ (g.permute l x) = g.permute l (R₀ x)

lemma aligns (a₀ : Rect M N) {P' : Field (fine l N) → ℝ}
    {U : Field (fine l M)} {V : Field M} {O : Op l M} {R₀ : Op l N}
    (b : ReadsOp P V U τ O)
    (f : ReadsOp P' (a₀.copy V) ((a₀.finer l).copy U) τ R₀)
    (d : ∀ᶠ Z in 𝓝 U, P' ((a₀.finer l).copy Z) = a₀.degree * P Z)
    (h : ∀ᶠ Z in 𝓝 ((a₀.finer l).copy U), ∀ g : Translation a₀,
      P' ((g.finer l).roll Z) = P' Z) :
    Aligned a₀ O R₀ := by
  obtain ⟨F,rfl⟩ := b
  obtain ⟨G,rfl⟩ := f
  have y (g : Translation a₀) (x) : G.op (g.permute l x) = g.permute l (G.op x) :=
    commutation (g.onto _) g.isometry (g.turn_bare (V₀ := V) (τ := τ)
      ((at_displaced _).eventually (h.mono fun _ k => k g))) G.symm G.second x
  refine ⟨invariant_hessian (a₀.bare U V ((at_displaced U).eventually d)) a₀.diagonal_inner
    ?_ F.symm G.symm F.second G.second,y⟩
  intro x
  apply a₀.fixed_modes
  intro g
  rw [← y,g.constant]

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
