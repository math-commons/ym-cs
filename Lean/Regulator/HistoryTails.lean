import HistoryComparisons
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

def RateRange (p : Setup l τ k) (m : ℕ+) (γ : ℝ) :=
  (∀ᶠ β : ℝ in atTop, ∀ n,
    Forest.FaceRound l τ p.r₀ p.r₀ k m.val n γ β) ∧
  ∀ P : ℝ, 0 < P → ∀ᶠ β : ℝ in atTop,
    Forest.ReturnRange l τ p.r₀ p.r₀ k m.val P γ β

theorem Comparisons.range {f : Family S₀ m'} (g : Comparisons f)
    (hl : 32 ≤ l.val) (ht : 0 < τ) :
    ∃ γ, 0 < γ ∧ RateRange S₀ m' γ := by
  obtain ⟨A,pair⟩ := g.samples
  obtain ⟨D,p⟩ := Forest.prices S₀.low
  let γ := min (S₀.t₀*S₀.r₀) (S₀.r₀/(2*τ)) / 32
  have u := S₀.small
  have t := S₀.power
  have j : 0 < γ := by unfold γ; positivity
  have y : 32*γ = min (S₀.t₀*S₀.r₀) (S₀.r₀/(2*τ)) := by unfold γ; ring
  have v := y.trans_le (min_le_left _ _)
  have w := y.trans_le (min_le_right _ _)
  have b := Forest.count_ge (doubled m')
  exact ⟨γ,j,Forest.all_rounds hl u.le p t.le S₀.cost ht b j v w pair,
    fun P z => Forest.uniform_return hl u.le p t.le S₀.cost ht b j v w z pair⟩

/-- Unrestricted in both the number of earlier integrations and the
upper side lengths. The two box comparisons remain explicit. -/
def TailTheorem (l : ℕ+) (τ : ℝ) (k : ℤ) :=
  ∃ p : Setup l τ k, ∀ m : ℕ+, p.m ≤ m.val →
    Nonempty (Family p m) ∧ ∀ f : Family p m,
      Comparisons f → ∃ γ, 0 < γ ∧ RateRange p m γ

theorem tail_theorem (ht : 0 < τ) (hl : 32 ≤ l.val) (dsk : TestedIteration l τ k) :
    TailTheorem l τ k := by
  obtain ⟨p⟩ := make_setup dsk
  exact ⟨p,fun m v => ⟨p.boxes ht m v,fun _ g => g.range hl ht⟩⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
