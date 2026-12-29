import DeckObservation
import DeckAccuracy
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


variable {η γ cost : ℝ} {hs : 0 ≤ heat τ ε}
  {P' A' : Field (fine l N) → ℝ} {E' : Branch l N β τ P'} {B' : Branch l N β τ A'}
  {W₁ : Comparison.Window l N} {J' : Laws (fine l N)}
  (a₀ : Double M N)
  (one : LayerCut t c b ε δ η γ D B E J W₀ hs)
  (two : LayerCut t c b ε δ η γ D B' E' J' W₁ hs)
  (ht : 0 < τ) (pc : 0 < c) (cb : c < b)


variable (budget : FoldBudget l k t c η γ D cost μ)

include one two ht pc cb budget in
/-- Compare the actual conditional laws at any matched integration
after independently chosen classical and interacting prefixes. -/
theorem history_tests
    (hl : 2 ≤ l.val) (height : Tall m₀ M) (large : 4 ≤ m₀)
    (he : 0 < ε) (rad : ε ≤ δ)
    (prev : CutPath l τ t c b δ η γ D k n β A J)
    (prev' : CutPath l τ t c b δ η γ D k n β A' J')
    (j : Bool) (hu : ‖u‖ ≤ c) :
    PhysicalTests a₀ height τ ε (δ/ε) η
      (2*Forest.coverBill (fine l M) cost μ (l.val*m₀) 4) budget.scale
      W₀ W₁ (weightOf j J) (weightOf j J')
      (normalizedAction β P) (normalizedAction β P') (expPoint t u)
      (E.center (expPoint t u)) := by
  have lt := finer_height height l
  have w := large.trans (Nat.le_mul_of_pos_left _ l.property)
  have z := fold_all ht pc cb budget prev prev' (a₀.finer l) rfl lt w
  obtain ⟨f,g,m,twoLaw⟩ := z
  obtain ⟨dr,_,_⟩ := next_turn a₀ two ht g
  obtain ⟨dc,c₀,_⟩ := next_copy a₀ one two ht f g
  have prior := (twoLaw j).full hl ((bill_nn _).trans budget.charge) budget.frequency
    (by exact_mod_cast Nat.mul_pos l.property (show 0 < m₀ by omega))
  rw [Nat.cast_mul] at prior
  exact physical_tests a₀ one.localAt two.localAt one.window two.window pc c₀ dc dr
    one.read two.read two.price m height he rad budget.scale j hu prior
end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
