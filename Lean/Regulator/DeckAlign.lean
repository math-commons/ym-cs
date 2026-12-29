import DeckContinue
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


variable (a₀ : Double M N)
  {P' : Field (fine l N) → ℝ} {E' : Branch l N β τ P'}
  (baseReg : SmoothBranch E t c) (fullReg : SmoothBranch E' t c)
  (modes₀ : Free l N ≃ Free l M × Bool)
  (hp : ∀ i, (modes₀ i).1 = a₀.slot i)


open YMCS.HighForm

def ReadsOp (A : Field (fine l M) → ℝ) (V : Field M) (U : Field (fine l M))
    (τ : ℝ) (O : Op l M) :=
  ∃ W : Form (Slice.bare l M τ A V U), W.op = O

lemma actual_op (sm : SmoothBranch E t c)
    (win : Returns E W₀ t c ε δ) (hu : ‖u‖ ≤ c) :
    ReadsOp (normalizedAction β P) (expPoint t u) (E.center (expPoint t u))
      τ (localOp E t u) := by
  obtain ⟨_,_,m,r⟩ := sm
  obtain ⟨w⟩ := win.forms _ hu
  exact ⟨w,(r u (hu.trans_lt m)).2.2 w⟩

def Aligned (a₀ : Double M N) (modes₀ : Free l N ≃ Free l M × Bool)
    (O : Op l M) (R₀ : Op l N) :=
  (∀ x, R₀ (a₀.diagonalMap l x) = a₀.diagonalMap l (O x)) ∧
  ∀ x, R₀ (Forest.Repeated.exchange modes₀ x) = Forest.Repeated.exchange modes₀ (R₀ x)

include hp in
lemma aligns {U : Field (fine l M)} {V : Field M} {O : Op l M} {R₀ : Op l N}
    (b : ReadsOp P V U τ O)
    (f : ReadsOp P' (a₀.copy V) ((a₀.finer l).copy U) τ R₀)
    (d : ∀ᶠ Z in 𝓝 U, P' ((a₀.finer l).copy Z) = 2 * P Z)
    (h : ∀ᶠ Z in 𝓝 ((a₀.finer l).copy U), P' ((a₀.finer l).roll Z) = P' Z) :
    Aligned a₀ modes₀ O R₀ := by
  obtain ⟨F,rfl⟩ := b
  obtain ⟨G,rfl⟩ := f
  have e := a₀.turn_bare (V₀ := V) (τ := τ) modes₀ hp ((at_displaced _).eventually h)
  exact ⟨(a₀.chart modes₀ hp).hessian (a₀.bare U V ((at_displaced U).eventually d))
    e F.symm G.symm F.second G.second,a₀.commute modes₀ hp e G⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
