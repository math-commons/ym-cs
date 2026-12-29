import DeckPath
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

include ht two in
lemma next_turn (g : (a₀.finer l).invariant A') :
    (a₀.finer l).invariant P' ∧
      (∀ᶠ V in 𝓝 (1 : Field N), E'.center (a₀.roll V) = (a₀.finer l).roll (E'.center V)) ∧
      a₀.invariant B'.output := by
  have w := a₀.stationary_turn B' g two.solved.choose_spec ht
  refine ⟨?_,?_,w.mono fun _ r => r.2⟩
  · filter_upwards [g,two.action,(a₀.finer l).roll_limit.eventually two.action] with V v e d
    exact d.trans (v.trans e.symm)
  filter_upwards [w,two.centers,a₀.roll_limit.eventually two.centers] with V v e d
  rw [e,d,v.1]

include ht one two in
lemma next_copy (f : (a₀.finer l).restricts A A') (g : (a₀.finer l).invariant A') :
    (a₀.finer l).restricts P P' ∧
      (∀ᶠ V in 𝓝 (1 : Field M), E'.center (a₀.copy V) = (a₀.finer l).copy (E.center V)) ∧
      a₀.restricts B.output B'.output := by
  have w := a₀.stationary_copy B B' f g one.solved.choose_spec two.solved.choose_spec ht
  refine ⟨?_,?_,w.mono fun _ r => r.2⟩
  · filter_upwards [f,one.action,(a₀.finer l).copy_limit.eventually two.action] with V v e d
    rw [e,d,v]
  filter_upwards [w,one.centers,a₀.copy_limit.eventually two.centers] with V v e d
  rw [e,d,v.1]

def BothAngular (l : ℕ+) (cost μ t c : ℝ) (m : ℕ) (a₀ : Double M N) (X : Laws M) (Y : Laws N) :=
  ∀ j : Bool, Forest.FoldHistory l 2 cost μ m (weightOf j X) (weightOf j Y) (Angles a₀ t c)

def FoldedAt (l : ℕ+) (cost μ t c : ℝ) (m : ℕ) (a₀ : Double M N)
    (A : Field M → ℝ) (D : Field N → ℝ) (X : Laws M) (Y : Laws N) :=
  a₀.restricts A D ∧ a₀.invariant D ∧ Turns a₀ t c Y ∧ BothAngular l cost μ t c m a₀ X Y

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
