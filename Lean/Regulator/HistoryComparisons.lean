import HistorySamples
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

/-- Per depth, (9P) is used only at the identity. No bound on a
complex logarithm is requested here. -/
def Centers (z : Boxes S₀ m' β n) (A : ℝ) :=
  2*Real.log (z.half.Y.e 1) - Real.log (z.full.Y.e 1) ≤ A ∧
  2*Real.log (z.half.Y.p 1) - Real.log (z.full.Y.p 1) ≤ A

/-- On original probabilities, with no cut on the target history. -/
def Strips (z : Boxes S₀ m' β n) :=
  ∀ {N M : Shape} {W : Laws N} {X : Laws M},
    Forest.ForwardHistory l τ S₀.r₀ S₀.r₀ k n β W X X →
    Tall (2*m'.val) M → Forest.Reflected z.full z.half W X

def Comparisons (f : Family S₀ m') :=
  ∃ A, ∀ᶠ β : ℝ in atTop, ∀ h : S₀.B ≤ β, ∀ n,
    Centers (f β h n) A ∧ Strips (f β h n)

theorem reduce_positive {f : Family S₀ m'} (hl : 2 ≤ l.val)
    {cost μ L : ℝ} (p : 0 ≤ cost) (j : 0 < μ) (a : 1 ≤ L)
    (data : ∀ᶠ β : ℝ in atTop, ∀ h : S₀.B ≤ β, ∀ n, let z := f β h n
      Forest.PositiveInputs z.full z.half (count (doubled m')) cost μ L) :
    Comparisons f := by
  refine ⟨4*Forest.coverReserve cost μ 4 * count (doubled m'),?_⟩
  filter_upwards [data] with β t
  intro h n
  let i := t h n
  have y : count (f β h n).half.last ≤ count (doubled m') := by
    rw [(f β h n).slab,ratio_double]
    linarith [Forest.count_pos (halved m')]
  obtain ⟨_,g,u⟩ := i.empty
  obtain ⟨_,q,v⟩ := i.pair
  refine ⟨⟨g.center hl p j a y u,q.center hl p j a y v⟩,?_⟩
  intro N M W X chain tall e
  obtain ⟨w,x₀,y₀⟩ := i.strips chain tall e
  exact ⟨w,YMCS.StripPrice.Transfer.bound x₀,YMCS.StripPrice.Transfer.bound y₀⟩

theorem Comparisons.samples {f : Family S₀ m'} (g : Comparisons f) :
    ∃ A, ∀ᶠ β : ℝ in atTop, ∀ n,
      Forest.TwoSamples l τ S₀.r₀ S₀.r₀ k m'.val n β S₀.C S₀.c₀ S₀.t₀
        (count (doubled m')) A := by
  obtain ⟨A,u⟩ := g
  refine ⟨A,?_⟩
  filter_upwards [u,eventually_ge_atTop S₀.B] with β v p
  intro n
  let z := f β p n
  obtain ⟨⟨x,y⟩,w⟩ := v p n
  exact ⟨z.full,z.half,z.ratio,(congrArg Forest.count z.cube).le,x,y,w⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
