import LoopMarkedInkModel
/-!
# All central and mixed logarithms along a measured plan
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open Stable
variable {l : ℕ+} {M N : Shape} {β₀ β τ t b ε δ ξ Z μ₁ H₁ : ℝ}
    {m H R K : ℝ} {s₀ s : Scale l m H}
    {σ : ℝ} {hσ : 0 ≤ σ} {k : ℤ}
    {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {i : ℕ} {G : Dens (fine l M)} {E : Branch l M β τ (candidate i t β A G)}
    {J : Field M → ℂ} {U : (Field N → ℂ) → Field M → ℂ}
    {w₁ B₀ : ℝ}
    (C : Contour N)
    (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U)

namespace Ink
variable {r : ℕ} (e : Fin r ≃ Fin C.word.length × Color × Color)

def Trace (w₁ : ℝ) : ∀ {i M β J U},
    Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U →
      Boxes C M t b → Series (Var M r) → Series (Var M r) →
      (Fin r → Series (Fin r)) → Prop
  | _,_,_,_,_, .start _,V,T,K₁,X => V = ColourPath.cells t b C ∧ T = 0 ∧ K₁ = 0 ∧ X = 0
  | _,_,_,_,_, .next (M := M) (i := i) (E := E) (ε := ε) old _ _ _ _ read,V,T,K₁,X =>
    ∃ (V₀ : Boxes C (fine l M) t b) (T₀ K₀ : Series (Var (fine l M) r))
      (X₀ : Fin r → Series (Fin r)),
      Trace w₁ old V₀ T₀ K₀ X₀ ∧
      ∃ (stage : Stage M (fine l M) t b read.D) (W : CoreForm E t 0)
        (L : Fin C.word.length → Model l M ε δ) (Y : Series (Var M r)),
        stage.field = stationField E read.P t ∧
        (∀ j, Chart.Fits W (V₀ j) (L j)) ∧
        (∀ j, cost (leaves hσ (old.locations C ∘ slot e) j) (touch (labels M j) Y)
          ≤ price2 s δ * ε^2 * reduced l w₁ i) ∧
        V = stage.pull ∘ V₀ ∧ T = carry read.D T₀ Y ∧ K₁ = credit read.D K₀ Y ∧
        X = (fun j => X₀ j + perSlot (L ∘ slot e) (left e) (right e) j)

def Tracks (w₁ : ℝ) (V : Boxes C M t b) (T K₁ : Series (Var M r))
    (X : Fin r → Series (Fin r)) : Prop :=
  (∀ j, (V j).value = (ColourPath.cells t b C j).value ∘ π₁.back) ∧
  Trace C e w₁ π₁ V T K₁ X ∧
  State e l hσ (π₁.locations C ∘ slot e) (fixed s δ β₀ w₁) V
    J (U (ColourPath.mark C (Laws.start N β₀ k).a)) T K₁ ∧
  (∀ j, ‖incident K₁ j - X j‖ ≤ totalBill s δ β₀ w₁ β) ∧
  (0 < i → ∀ v : AngleSlot M → ℝ, ‖v‖ ≤ b → J (expPoint t v) ≠ 0)

#print axioms Trace
#print axioms Tracks
end Ink
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
