import HistoryComparisons
import CellUse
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

open Forest.Coupling

theorem finite_strips (z : Boxes S₀ m' β n)
    (hl : 2 ≤ l.val) (h : 58 ≤ m'.val)
    (p : 0 ≤ β) (d : ∀ j ∈ ({0,k} : Finset ℤ), FiniteWilson j (β*(l.val:ℝ)^n) (l.val^n*m'.val)) : Strips z := by
  have i : Full m'.val z.full.last := by rw [z.cube]; exact fun _ => rfl
  have j : Half m'.val z.half.last := by
    rw [z.slab]
    intro a
    simp only [halved]
    split <;> rfl
  intro N M W X run w
  exact finite_use hl h i j p d run w

/-- The two estimates can now be stated independently. The first is
only on the positive restricted identity densities. The second is
at the bare cutoff, with no blocking, small-field or history data. -/
theorem compare_finite {f : Family S₀ m'} (hl : 2 ≤ l.val) (h : 58 ≤ m'.val)
    (c₀ : ∃ A, ∀ᶠ β : ℝ in atTop, ∀ h : S₀.B ≤ β, ∀ n, Centers (f β h n) A)
    (s₀ : ∀ᶠ β : ℝ in atTop, ∀ n : ℕ,
      ∀ j ∈ ({0,k} : Finset ℤ), FiniteWilson j (β*(l.val:ℝ)^n) (l.val^n*m'.val)) : Comparisons f := by
  obtain ⟨A,b⟩ := c₀
  refine ⟨A,?_⟩
  filter_upwards [b,s₀,eventually_ge_atTop (0:ℝ)] with β c₁ c₂ p
  exact fun u n => ⟨c₁ u n,finite_strips _ hl h p (c₂ n)⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
