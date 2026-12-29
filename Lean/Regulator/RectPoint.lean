import RectNext
import RectDet
import DeckWindow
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
variable {η γ K : ℝ} {J : Laws (fine l M)}

def AtPoint (W : Comparison.Window l M) (F : Field (fine l M) → ℂ)
    (τ t c ε δ γ K η : ℝ) (A : Field (fine l M) → ℝ)
    (V₁ : Field M) (U₁ : Field (fine l M)) (O : Op l M)
    {L : Type} {n : ℝ} (geo : Conditioning.Cover (Free l M) L n) (w : ℂ) :=
  ∃ P : Form (Slice.bare l M τ A V₁ U₁), P.op = O ∧
    Comparison.Identifies W P ε (δ/ε) ∧
    (∀ X ∈ Gibbs.box (Free l M) (δ/ε), Reenters t c (Comparison.displaced P ε X)) ∧
    YMCS.SignedCover.TiltDisk.Selected volume geo η (δ/ε) (signedPacket P F ε (δ/ε)) w ∧
    ∀ i j, Real.exp (γ*dist (anchor l M i) (anchor l M j)) *
      ∑ a : Axis, |applyReal P.symm Real.log (pulse j a) i a| ≤ K

theorem at_point (sm : SmoothBranch E t c)
    (z₁ : ChartFor τ t c ε δ η (normalizedAction β P) E.center J W₀)
    (r₀ : Prices E t c γ K) (j : LawIndex) (hu : ‖u‖ ≤ c)
    {L' : Type} {n' : ℝ} (geo : Conditioning.Cover (Free l M) L' n')
    {w : ℂ} (sel : ∀ F : CoreForm E t u,
      YMCS.SignedCover.TiltDisk.Selected volume geo η (δ/ε)
        (signedPacket F (component J j) ε (δ/ε)) w) :
    AtPoint W₀ (component J j) τ t c ε δ γ K η (normalizedAction β P)
      (expPoint t u) (E.center (expPoint t u)) (localOp E t u) geo w := by
  obtain ⟨_,_,e,h⟩ := sm
  obtain ⟨F,a,b,_⟩ := z₁.reads _ hu
  exact ⟨F,(h _ (hu.trans_lt e)).2.2 F,a,b,sel F,r₀ _ hu F⟩

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
