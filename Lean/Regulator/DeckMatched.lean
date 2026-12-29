import DeckLast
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


/-- Use one sample on each shape, chosen before the comparison
partner, the angular field, and the test. -/
def MatchedAt (p : Setup l τ k) (C μ : ℝ) :=
  ∃ (γ D : ℝ) (w : FoldBudget l k p.t p.c (rateOut p.s₂) γ D C μ),
    ∀ m₀ : ℕ, p.m ≤ m₀ → ∀ β : ℝ, p.B ≤ β → ∀ n : ℕ,
    ∃ f : ∀ M, Tall m₀ M → p.Sample m₀ n β,
      (∀ M h, (f M h).last = M ∧ p.Record β m₀ n (f M h) ∧ AngularPositive p m₀ n β (f M h)) ∧
      ∀ M h N g, AngularAccuracy p C μ m₀ n β (f M h) (f N g) ∧
        ∀ i, n = i+1 → ∀ (a : Double (f M h).last (f N g).last)
          (m : ℕ) (height : Tall m (f M h).last), 4 ≤ m →
            LastTests l k i τ β p.t p.b p.c p.ε (rateOut p.s₂) γ D C μ w.scale
              a height (f M h).Y (f N g).Y

theorem MatchedAt.centers {p : Setup l τ k} {C₄ : ℝ}
    (m : MatchedAt p C₄ μ) : SimultaneousAt p C₄ μ := by
  obtain ⟨_,_,_,t⟩ := m
  intro _ a _ b n
  obtain ⟨f,e,w⟩ := t _ a _ b n
  exact ⟨f,e,fun M h N g => (w M h N g).1⟩

theorem matched (hl : 2 ≤ l.val) (ht : 0 < τ)
    (input : TestedCoupled l τ k) :
    ∃ (p : Setup l τ k) (C μ : ℝ), 0 ≤ C ∧ 0 < μ ∧ Gate p.t ∧ MatchedAt p C μ := by
  obtain ⟨p,γ,D,C,μ,w,ready⟩ := setup_both input
  refine ⟨p,C,μ,(bill_nn _).trans w.charge,w.frequency,w.gate,γ,D,w,?_⟩
  intro m₀ e β h n
  have x (M : Shape) (u : Tall m₀ M) : ∃ s, Tracks p γ D m₀ β n M s :=
    sample_paired p ready ht h n _ e M u
  refine ⟨fun M u => (x M u).choose,?_,?_⟩
  · intro M u
    obtain ⟨a,b,_,s⟩ := (x M u).choose_spec
    exact ⟨a,b,s.positive w p.room.strict⟩
  intro M u N g
  refine ⟨accuracy_of_tracks hl ht w (x M u).choose_spec (x N g).choose_spec,?_⟩
  obtain ⟨_,_,_,s⟩ := (x M u).choose_spec
  obtain ⟨_,_,_,t⟩ := (x N g).choose_spec
  intro i y a m v j
  subst n
  exact last_tests ht p.room.live p.room.strict w s t a rfl v j hl

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
