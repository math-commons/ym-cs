import DeckLive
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


/-- One choice for a shape does not depend on the shape it will later be
compared to or on the requested lower bound for the shortest period. -/
def Tracks (p : Setup l τ k) (γ D : ℝ) (m₀ : ℕ) (β : ℝ) (n : ℕ)
    (M : Shape) (s : p.Sample m₀ n β) :=
  s.last = M ∧ p.Record β m₀ n s ∧
    ∃ F, CutPath l τ p.t p.c p.b p.ε (rateOut p.s₂) γ D k n β F s.Y

def AngularAccuracy (p : Setup l τ k) (C μ : ℝ) (m₀ n : ℕ) (β : ℝ)
    (s₁ s₂ : p.Sample m₀ n β) :=
  ∀ (a : Double s₁.last s₂.last) (m : ℕ), 4 ≤ m → Tall m s₁.last →
    ∀ (j : Bool) U V, Angles a p.t p.c U V →
      |Real.log (weightOf j s₁.Y U) - Real.log (weightOf j s₂.Y V)/2| ≤
        2*Forest.coverBill s₁.last C μ m 4

theorem accuracy_of_tracks {p : Setup l τ k} {γ D C μ : ℝ}
    (hl : 2 ≤ l.val) (ht : 0 < τ)
    (w : FoldBudget l k p.t p.c (rateOut p.s₂) γ D C μ)
    {s₁ s₂ : p.Sample m₀ n β}
    (x : Tracks p γ D m₀ β n M s₁) (y : Tracks p γ D m₀ β n N s₂) :
    AngularAccuracy p C μ m₀ n β s₁ s₂ := by
  obtain ⟨_,_,_,s⟩ := x
  obtain ⟨_,_,_,t⟩ := y
  intro a m g tall j
  have e := fold_all ht p.room.live p.room.strict w s t a rfl tall g
  have v : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  exact (e.2.2.2 j).full hl ((bill_nn _).trans w.charge) w.frequency v

def AngularPositive (p : Setup l τ k) (m n : ℕ) (β : ℝ) (s : p.Sample m n β) :=
  ∀ j g u, ‖u‖ ≤ p.c → 0 < weightOf j s.Y (rotate g (expPoint p.t u))

/-- The choices are made simultaneously for *all* large rectangular
tori. The lower bound m₀ in the record may be weaker than the actual
lower bound m used in the exponential rate. -/
def SimultaneousAt (p : Setup l τ k) (C μ : ℝ) :=
  ∀ m₀ : ℕ, p.m ≤ m₀ → ∀ β : ℝ, p.B ≤ β → ∀ n : ℕ,
    ∃ f : ∀ M, Tall m₀ M → p.Sample m₀ n β,
      (∀ M h, (f M h).last = M ∧ p.Record β m₀ n (f M h) ∧ AngularPositive p m₀ n β (f M h)) ∧
      ∀ M h N g, AngularAccuracy p C μ m₀ n β (f M h) (f N g)

theorem simultaneous (hl : 2 ≤ l.val) (ht : 0 < τ)
    (input : TestedCoupled l τ k) :
    ∃ (p : Setup l τ k) (C μ : ℝ), 0 ≤ C ∧ 0 < μ ∧ Gate p.t ∧ SimultaneousAt p C μ := by
  obtain ⟨p,γ,D,C,μ,w,ready⟩ := setup_both input
  refine ⟨p,C,μ,(bill_nn _).trans w.charge,w.frequency,w.gate,?_⟩
  intro m₀ e β h n
  have x (M : Shape) (u : Tall m₀ M) : ∃ s, Tracks p γ D m₀ β n M s :=
    sample_paired p ready ht h n _ e M u
  refine ⟨fun M u => (x M u).choose,?_,?_⟩
  · intro M u
    obtain ⟨a,b,_,s⟩ := (x M u).choose_spec
    exact ⟨a,b,s.positive w p.room.strict⟩
  exact fun M u N g => accuracy_of_tracks hl ht w (x M u).choose_spec (x N g).choose_spec

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
