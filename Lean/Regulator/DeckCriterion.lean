import DeckSamples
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


open Smoothing.MatrixData Criterion VacuumDensity Inputs

theorem regulator_comparison (hl : 2 ≤ l.val) (ht : 0 < τ)
    (input : ThreeDisk l τ L₀) (sm : SmallResponse l τ) (k : ℤ) :
    ∃ (p : Setup l τ k) (A : ℝ), ∀ m : ℕ+, p.m ≤ m.val → 4 ≤ m.val →
      ∃ f : Family p m, ∀ β (h : p.B ≤ β) (n : ℕ),
        Centers (f β h n) (A * count (halved m)) :=
  double_cover hl ht (coupled_iteration hl ht input sm k)

/-- Only the bare strip estimate is required to use the rate argument.
The matched families and their comparison price precede that test. -/
def StripCriterion (l : ℕ+) (τ : ℝ) (k : ℤ) :=
  ∃ (p : Setup l τ k) (A : ℝ), ∀ m : ℕ+, p.m ≤ m.val → 4 ≤ m.val →
    (∃ f : Family p m, ∀ β (h : p.B ≤ β) (n : ℕ),
      Centers (f β h n) (A * count (halved m))) ∧
    (58 ≤ m.val → SingleCell l k m.val →
      (∃ γ, 0 < γ ∧ RateRange p m γ) ∧
      ∀ P : ℝ, ∀ᶠ j : ℕ in atTop, ∀ M : Shape, Forest.Fold.roomier M j →
        Forest.count M ≤ P*(j:ℝ)^3 → FixedMass p M)

theorem strip_only (hl : 32 ≤ l.val) (ht : 0 < τ)
    (input : ThreeDisk l τ L₀) (sm : SmallResponse l τ) (k : ℤ) :
    StripCriterion l τ k := by
  obtain ⟨p,A,g⟩ := regulator_comparison (by omega) ht input sm k
  refine ⟨p,A,?_⟩
  intro m q h
  obtain ⟨f,y⟩ := g m q h
  refine ⟨⟨f,y⟩,?_⟩
  intro h₁ x
  have u := compare_bare (f := f) (by omega) h₁ ⟨_,Eventually.of_forall y⟩ x
  obtain ⟨γ,s,v⟩ := u.range hl ht
  exact ⟨⟨γ,s,v⟩,v.mass (by omega) ht s q⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
