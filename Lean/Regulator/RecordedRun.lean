import OrbitHistory
import CutHistory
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
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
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

variable {A₀ : Frame.Chart} {v w : Level} {U U' : Sub v w} {n : ℕ}
variable {k : ℤ} {cuts : ℕ → ℝ} {N : Shape} {β₀ : ℝ}


/-- This predicate is imposed on the *actual* intermediate laws.
It may tie a law to one prescribed classical level and a particular
family of correction rows, independently of the chosen local profile. -/
abbrev RecordTest := ℕ → (w : Level) → Laws w.grid → Prop

/-- A single nested family of cuts, with a test at every prefix. -/
inductive RecordedRun (test : RecordTest) (s₁ s₂ : Scale l m₁ H₁) (R K t b τ : ℝ) (cuts : ℕ → ℝ)
    (N : Shape) (β₀ : ℝ) (k : ℤ) : ℕ → (v : Level) →
    Laws v.grid → Laws v.grid → Profile v.grid → Prop where
  | start (v : Level) (a : v.grid = N) (e : v.coupling = β₀)
      (tag : test 0 v (Laws.start v.grid v.coupling k)) :
    RecordedRun test s₁ s₂ R K t b τ cuts N β₀ k 0 v
      (Laws.start v.grid v.coupling k) (Laws.start v.grid v.coupling k)
      (Profile.initial v.grid v.coupling k)
  | next {n : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)}
      {A : Field (fine l M) → ℝ} {G : Dens (fine l M)} {F : Dens M}
      {B : Branch l M β τ A} {I J : Laws (fine l M)} {T : Profile (fine l M)}
      {E : Branch l M β τ (candidate n t β A G)} {W₀ : Comparison.Window l M}
      {ε : ℝ} (past : RecordedRun test s₁ s₂ R K t b τ cuts N β₀ k n ⟨fine l M,β,C,A,G⟩ I J T)
      (p : 0 < ε) (z : 0 < cuts n) (w : β*ε^2 = l.val) (h : 0 ≤ heat τ ε)
      (c : Move s₁ s₂ R K t b ε (cuts n) B E W₀)
      (tag : test (n+1) ⟨M,β/l.val,Schur.step l M τ C,B.output,F⟩ (J.out W₀.cut h)) :
    RecordedRun test s₁ s₂ R K t b τ cuts N β₀ k (n+1)
      ⟨M,β/l.val,Schur.step l M τ C,B.output,F⟩
      (I.out (Cut.whole l M) h) (J.out W₀.cut h) (resultProfile T c.returns)

variable {test : RecordTest} {I₁ J₁ : Laws v.grid} {T₁ : Profile v.grid}
  (c : RecordedRun test s₁ s₂ R K t b τ cuts N β₀ k n v I₁ J₁ T₁)

include c
theorem RecordedRun.forget :
    OrbitRun s₁ s₂ R K t b τ cuts N β₀ k n v I₁ J₁ T₁ := by
  induction c with
  | start v a e _ => exact .start v a e
  | next _ p z w h m _ ih => exact .next ih p z w h m

theorem RecordedRun.tested : test n v J₁ := by
  cases c with
  | start _ _ _ a => exact a
  | next _ _ _ _ _ _ a => exact a

end
end YMCS.Torus.Vacuum.Slice.Continuation
