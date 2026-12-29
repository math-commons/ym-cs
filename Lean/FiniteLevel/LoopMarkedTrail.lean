import LoopMarkedPlanCost
/-!
# An exact record of the inherited series and all incident fourth-order bills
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

abbrev Book (C : Contour N) (M : Shape) :=
  ColourPath.Path C.word.length → Series (Var M C.word.length)
abbrev Boxes (C : Contour N) (M : Shape) (t b : ℝ) :=
  Fin C.word.length → Chart M t b
namespace Plan

def Trail (w₁ : ℝ) : ∀ {i M β J U},
    Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U →
      Boxes C M t b → Book C M → Book C M → Prop
  | _,_,_,_,_, .start _,V,T,K₁ => V = ColourPath.cells t b C ∧ T = 0 ∧ K₁ = 0
  | _,_,_,_,_, .next (M := M) (i := i) (E := E) (ε := ε) old _ _ _ _ read,V,T,K₁ =>
    ∃ (V₀ : Boxes C (fine l M) t b) (T₀ K₀ : Book C (fine l M)),
      Trail w₁ old V₀ T₀ K₀ ∧
      ∃ (stage : Stage M (fine l M) t b read.D) (W : CoreForm E t 0)
        (L : Fin C.word.length → Model l M ε δ) (Y : Book C M),
        stage.field = stationField E read.P t ∧
        (∀ j, Chart.Fits W (V₀ j) (L j)) ∧
        (∀ j, Calculated (old.locations C) (ColourPath.left j) (ColourPath.right j)
          L (Y j) hσ (price4 s δ (gain s δ) * ε^4 * reduced l w₁ i)) ∧
        V = stage.pull ∘ V₀ ∧
        T = (fun j => carry read.D (T₀ j) (Y j)) ∧
        K₁ = (fun j => credit read.D (K₀ j) (Y j))

def Keeps (w₁ : ℝ) (V : Boxes C M t b) (T K₁ : Book C M) : Prop :=
  (∀ j, (V j).value = (ColourPath.cells t b C j).value ∘ π₁.back) ∧
  π₁.Trail C w₁ V T K₁ ∧
  Account l hσ (π₁.locations C) (fixed s δ β₀ w₁) V ColourPath.left ColourPath.right
    J (U (ColourPath.mark C (Laws.start N β₀ k).a)) ColourPath.close T K₁

#print axioms Trail
#print axioms Keeps
end Plan
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
