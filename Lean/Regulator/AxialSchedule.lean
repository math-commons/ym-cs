import AxialCalibration
import GridPath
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
/-- Retain the particular windows used in a run as data, so the
remaining estimates may be requested on those windows alone. -/
inductive Schedule (test : RecordTest) (s₁ s₂ : Scale l m₁ H₁) (R K t b τ : ℝ) (cuts : ℕ → ℝ)
    (N : Shape) (β₀ : ℝ) (k : ℤ) : ℕ → (v : Level) →
    Laws v.grid → Laws v.grid → Profile v.grid → Type where
  | start (v : Level) (a : v.grid = N) (e : v.coupling = β₀)
      (tag : test 0 v (Laws.start v.grid v.coupling k)) :
    Schedule test s₁ s₂ R K t b τ cuts N β₀ k 0 v
      (Laws.start v.grid v.coupling k) (Laws.start v.grid v.coupling k)
      (Profile.initial v.grid v.coupling k)
  | next {n : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)}
      {A : Field (fine l M) → ℝ} {G : Dens (fine l M)} {F : Dens M}
      {B : Branch l M β τ A} {I J : Laws (fine l M)} {T : Profile (fine l M)}
      {E : Branch l M β τ (candidate n t β A G)} {W₀ : Comparison.Window l M}
      {ε : ℝ} (past : Schedule test s₁ s₂ R K t b τ cuts N β₀ k n ⟨fine l M,β,C,A,G⟩ I J T)
      (p : 0 < ε) (z : 0 < cuts n) (w : β*ε^2 = l.val) (h : 0 ≤ heat τ ε)
      (c : Move s₁ s₂ R K t b ε (cuts n) B E W₀)
      (tag : test (n+1) ⟨M,β/l.val,Schur.step l M τ C,B.output,F⟩ (J.out W₀.cut h)) :
    Schedule test s₁ s₂ R K t b τ cuts N β₀ k (n+1)
      ⟨M,β/l.val,Schur.step l M τ C,B.output,F⟩
      (I.out (Cut.whole l M) h) (J.out W₀.cut h) (resultProfile T c.returns)

variable {i : ℕ} {a : ℝ}
variable {test : RecordTest} {I₁ J₁ : Laws v.grid} {T' : Profile v.grid}
  (plan : Schedule test s₁ s₂ R K t a τ cuts N β₀ k i v I₁ J₁ T')

namespace Schedule

theorem select (r : RecordedRun test s₁ s₂ R K t a τ cuts N β₀ k i v I₁ J₁ T') :
    Nonempty (Schedule test s₁ s₂ R K t a τ cuts N β₀ k i v I₁ J₁ T') := by
  induction r with
  | start v h e tag => exact ⟨.start v h e tag⟩
  | next _ p z w h c tag ih => exact ⟨.next ih.some p z w h c tag⟩

include plan in
theorem run : RecordedRun test s₁ s₂ R K t a τ cuts N β₀ k i v I₁ J₁ T' := by
  induction plan with
  | start v h e tag => exact .start v h e tag
  | next _ p z w h c tag ih => exact .next ih p z w h c tag

/-- Exactly one test, on the incoming law, per integration. -/
def ready (p : Comparison.Budget) :
    ∀ {i v I₁ J₁ T'}, Schedule test s₁ s₂ R K t a τ cuts N β₀ k i v I₁ J₁ T' → Prop
  | _,_,_,_,_,.start .. => True
  | _,_,_,_,_,.next (β := β) (I := I) (J := J) (W₀ := W) past _ _ _ h _ _ =>
    ready p past ∧ Nonempty (Checks (Laws.start N β₀ k) I J (W.cut.fail h)
      (p.K + p.L*p.v*β) (p.d*β))

end Schedule

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
