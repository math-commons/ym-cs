import DeckNext
import DeckTwo
import HistoryInputs
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {a₁ : ℝ} {hr : 0 ≤ a₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
variable {J : Laws (fine l M)} {T : Profile (fine l M)} {W₀ : Comparison.Window l M}

variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ}
  {S : YMCS.AnalyticHistory.Map (fine l M) M}
  {h : 0 < r} {D₀ δ₀ J₀ D₁ D₂ μ ν θ : ℝ}
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)

open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
variable {A₀ : Frame.Chart} {v w : Level} {U U' : Sub v w} {n : ℕ}
  {k : ℤ} {cuts : ℕ → ℝ} {N : Shape} {β₀ d₀ ξ L₀ T₀ : ℝ} {T₁ : Parameters}

namespace Combined
variable {j : ℤ} {C₁ : ℝ}

open TwoFields.Coarse (rawHigh highPrice trimRows)

namespace Axial
open TwoFields (Key toll Anchors)
open YMCS.Occurrence (power)
variable {s : Scale l m H} {I : Type} {p : I → Point (fine l M) 1}
  {G : TwoFields.Source l M I}

variable {z₀ : ℕ → Level} {book : Ledger z₀} {C₂ C₃ a : ℝ}
  {i j₀ : ℕ} {I₁ J₁ : Laws v.grid} {T' : Profile v.grid}

variable {bgt : Comparison.Budget}

variable {c : ℝ}

open Forest.Fold (roomier)
variable {test : RecordTest} {m₀ : ℕ}

variable {m' : ℕ+} {S₀ : Setup l τ k}
open Forest (count Reference Tall)

open Forest.Repeated


/-- Data from a single physical integration. All fields here are
one-torus statements, including the two weighted estimates. -/
structure LayerCut (t c b ε δ η γ D : ℝ) (B : Branch l M β τ A)
    (E : Branch l M β τ P) (J : Laws (fine l M))
    (W : Comparison.Window l M) (hs : 0 ≤ heat τ ε) : Prop where
  solved : ∃ C, Solved τ (fine l M) β C A
  action : P =ᶠ[𝓝 1] A
  centers : E.center =ᶠ[𝓝 1] B.center
  localAt : SmoothBranch E t c
  window : Returns E W t c ε δ
  read : ChartFor τ t c ε δ η (normalizedAction β P) E.center J W
  price : Prices E t c γ D
  live : ∀ j, PatchLive (component (J.out W.cut hs) j) t b

inductive CutPath (l : ℕ+) (τ t c b δ₀ η γ D : ℝ) (k : ℤ) :
    ℕ → {M : Shape} → ℝ → (Field M → ℝ) → Laws M → Prop where
  | start (M : Shape) (β : ℝ) :
    CutPath l τ t c b δ₀ η γ D k 0 (M := M) β (fun U => β * Torus.energy U)
      (Laws.start M β k)
  | next {n : ℕ} {M : Shape} {β ε : ℝ} {A P : Field (fine l M) → ℝ}
      (B : Branch l M β τ A) (E : Branch l M β τ P)
      {J : Laws (fine l M)} (W : Comparison.Window l M)
      (prev : CutPath l τ t c b δ₀ η γ D k n β A J)
      (he : 0 < ε) (rad : ε ≤ δ₀) (step : β*ε^2 = (l.val:ℝ))
      (hs : 0 ≤ heat τ ε) (data : LayerCut t c b ε δ₀ η γ D B E J W hs) :
    CutPath l τ t c b δ₀ η γ D k (n+1) (β/l.val) B.output (J.out W.cut hs)

lemma CutPath.laws {η γ : ℝ} {X : Laws M} {A' : Field M → ℝ}
    (p : CutPath l τ t c b δ η γ D k n β A' X) :
    X.Regular ∧ X.good := by
  induction p with
  | start M β => exact ⟨Laws.start_regular M β k,Laws.initial M β k⟩
  | next B E W _ _ _ _ hs _ ih => exact ⟨ih.1.step W hs,Laws.holds ih.2 W.cut hs⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
