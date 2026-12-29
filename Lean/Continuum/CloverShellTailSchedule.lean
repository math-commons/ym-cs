import CloverShellTailAdvance
/-! Every outgoing decision can be tested against the same incoming positive moment. -/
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

variable {H₀ t₃ T₃ : ℝ}
open Forest.Fold (weights amplitude surcharge)

variable {p₀ : Comparison.Budget} {D₃ B₀ F₀ : ℝ}

variable {test' : RecordTest}
  (plan : Schedule test' s₁ s₂ R K t c τ cuts N β₀ k i v I₁ J₁ T')
  (p₃ : 0 ≤ C₃)
  (a₀ : Admissible p₀ (Forest.Fold.responseCost C₃ r (t/2) μ) H₀ t₃ T₃ B₀)


open YMCS.Marked.Shell.MarkFlow (CoversRare smaller_event)

def Schedule.flex (p : Comparison.Budget) :
    ∀ {i v I₁ J₁ T'}, Schedule test s₁ s₂ R K t c τ cuts N β₀ k i v I₁ J₁ T' → Prop
  | _,_,_,_,_,.start .. => True
  | _,_,_,_,_,.next (β := β) (I := I) (J := J) (W₀ := W) past _ _ _ h _ _ =>
    Schedule.flex p past ∧ Nonempty (Checks (Laws.start N β₀ k) I J (W.cut.fail h)
      (p.K + p.L*p.v*β) (p.d*β)) ∧ CoversRare p (Laws.start N β₀ k) I J β

include plan p₃ a₀

theorem pay_flex {δ : ℝ} (weak : p₀.d ≤ δ) (h : B₀ ≤ v.coupling) (vol : p₀.v = boxSize v)
    (periods : Periods C₃ r t μ H₀ v.grid)
    (energy : Schedule.every (Energy C₃ r t μ) plan)
    (pos : Schedule.tails δ t₃ T₃ plan) :
    Schedule.flex p₀ plan := by
  induction plan with
  | start => exact trivial
  | @next i M β C A G F B I J T E W ε past y z w h₀ m tag ih =>
    change B₀ ≤ β/l.val at h
    have x : 1 ≤ (l.val:ℝ) := by exact_mod_cast l.property
    have j : B₀ ≤ β :=
      (le_mul_of_one_le_right a₀.low.le x).trans
        ((le_div_iff₀ (zero_lt_one.trans_le x)).mp h)
    have v : p₀.v = boxSize (⟨fine l M,β,C,A,G⟩ : Level) := vol.trans (length_step l M β).symm
    have u := periods.finer p₃ l
    have all : CoversRare p₀ (Laws.start N β₀ k) I J β := by
      intro f rare
      exact positives past a₀ u j (counts (a₀.low.trans_le j) v)
        (past.last energy.1) ⟨rare,pos.2.2⟩
    exact ⟨ih j v u energy.1 pos.1,all _ (smaller_event pos.2.1
      (mul_le_mul_of_nonneg_right weak (a₀.low.trans_le j).le)),all⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation

