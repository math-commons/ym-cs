import HistoryStrips
import RepeatHistory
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

lemma Boxes.double (z : Boxes S₀ m' β n) : Double z.half.last z.full.last := by
  rw [z.cube,z.slab]
  intro i
  simp only [doubled,halved]
  split <;> rfl

def Folds (z : Boxes S₀ m' β n) (cost μ δ : ℝ) :=
  Steps l cost μ δ k m'.val n z.double z.half.Y z.full.Y

lemma depth_zero (J : S₀.Sample m₀ 0 β) : J.Y = Laws.start J.last β k := by
  have u {M N : Shape} {W : Laws N} {X Y : Laws M}
      (g : Forest.ForwardHistory l τ S₀.r₀ S₀.r₀ k 0 β W X Y) : Y = Laws.start M β k := by
    cases g; rfl
  exact u J.history

theorem no_folds (z : Boxes S₀ m' β 0) (cost μ δ : ℝ) : Folds z cost μ δ := by
  unfold Folds
  rw [depth_zero,depth_zero]
  exact .bare _ _ _

theorem Folds.centers {cost μ δ : ℝ} (z : Boxes S₀ m' β n)
    (a : Folds z cost μ δ) (hl : 2 ≤ l.val) (e₁ : 4 ≤ m'.val) (r : 0 ≤ δ)
    (p : Squares.linkPrice * δ ≤ Forest.Repeated.width) (q : Forest.Repeated.bill k ≤ cost)
    (u : 0 < μ) (v : μ ≤ decayRate) :
    Centers z (4*Forest.coverReserve cost μ 4 * count (halved m')) := by
  have w := Steps.centers a hl z.half.size e₁ r p q u v
  rw [← z.slab]
  exact w

def Interactions (f : Family S₀ m') :=
  ∃ cost μ δ, 0 < δ ∧ Squares.linkPrice * δ ≤ Forest.Repeated.width ∧
    Forest.Repeated.bill k ≤ cost ∧ 0 < μ ∧ μ ≤ decayRate ∧
    ∀ᶠ β : ℝ in atTop, ∀ h : S₀.B ≤ β, ∀ n, Folds (f β h (n+1)) cost μ δ

theorem Interactions.centers {f : Family S₀ m'} (i : Interactions f)
    (hl : 2 ≤ l.val) (h : 4 ≤ m'.val) :
    ∃ A, ∀ᶠ β : ℝ in atTop, ∀ h : S₀.B ≤ β, ∀ n, Centers (f β h n) A := by
  obtain ⟨cost,μ,δ,j,p,q,u,v,g⟩ := i
  refine ⟨4*Forest.coverReserve cost μ 4 * count (halved m'),?_⟩
  filter_upwards [g] with β x
  intro b n
  refine Folds.centers _ ?_ hl h j.le p q u v
  cases n with
  | zero => exact no_folds ..
  | succ t => exact x b t

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
