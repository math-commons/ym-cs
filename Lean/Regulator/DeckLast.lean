import DeckActualTest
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


variable {η γ cost : ℝ} {A₁ : Field M → ℝ} {A₂ : Field N → ℝ}
  {J₀' : Laws M} {J₂ : Laws N} {β' : ℝ}

/-- The two physical laws ending at depth n+1, with actual identified
cuts and the comparison for every marked high-mode test on this layer. -/
def LastTests (l : ℕ+) (k : ℤ) (n : ℕ) (τ β t b c δ η γ D cost μ : ℝ)
    (r : 0 ≤ η) (a : Double M N) (height : Tall m₀ M) (X : Laws M) (Y : Laws N) :=
  ∃ (β₀ ε : ℝ) (A P : Field (fine l M) → ℝ) (A' P' : Field (fine l N) → ℝ)
    (B : Branch l M β₀ τ A) (B' : Branch l N β₀ τ A')
    (E : Branch l M β₀ τ P) (E' : Branch l N β₀ τ P')
    (J : Laws (fine l M)) (J' : Laws (fine l N))
    (W : Comparison.Window l M) (W' : Comparison.Window l N) (hs : 0 ≤ heat τ ε),
    β = β₀/l.val ∧ β₀*ε^2 = (l.val:ℝ) ∧ 0 < ε ∧ ε ≤ δ ∧
    CutPath l τ t c b δ η γ D k n β₀ A J ∧ CutPath l τ t c b δ η γ D k n β₀ A' J' ∧
    LayerCut t c b ε δ η γ D B E J W hs ∧ LayerCut t c b ε δ η γ D B' E' J' W' hs ∧
    X = J.out W.cut hs ∧ Y = J'.out W'.cut hs ∧
    ∀ j u, ‖u‖ ≤ c →
      PhysicalTests a height τ ε (δ/ε) η (2*Forest.coverBill (fine l M) cost μ (l.val*m₀) 4)
        r W W' (weightOf j J) (weightOf j J') (normalizedAction β₀ P) (normalizedAction β₀ P')
        (expPoint t u) (E.center (expPoint t u))

theorem last_tests (ht : 0 < τ) (pc : 0 < c) (cb : c < b)
    (budget : FoldBudget l k t c η γ D cost μ)
    (base₀ : CutPath l τ t c b δ η γ D k (n+1) β A₁ J₀')
    (full₀ : CutPath l τ t c b δ η γ D k (n+1) β' A₂ J₂)
    (a₀ : Double M N) (he : β = β') (height : Tall m₀ M) (large : 4 ≤ m₀) (hl : 2 ≤ l.val) :
    LastTests l k n τ β t b c δ η γ D cost μ budget.scale a₀ height J₀' J₂ := by
  cases base₀ with
  | @next _ _ β ε A P B E J W hist positive rad step hs layer =>
    cases full₀ with
    | @next _ _ β' ε' A' P' B' E' J' W' hist' positive' rad' step' hs' layer' =>
      have g : 0 < (l.val:ℝ) := by positivity
      have k : β = β' := (div_left_inj' g.ne').mp he
      subst β'
      have q : 0 < β := pos_of_mul_pos_left (step.trans_gt g) (sq_nonneg _)
      have a : ε = ε' := by
        have d := mul_left_cancel₀ q.ne' (step.trans step'.symm)
        nlinarith only [d,positive,positive']
      subst ε'
      exact ⟨β,ε,A,P,A',P',B,B',E,E',J,J',W,W',hs,rfl,step,positive,rad,hist,hist',
        layer,layer',rfl,rfl,fun j _ u => history_tests a₀ layer layer' ht pc cb budget
          hl height large positive rad hist hist' j u⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
