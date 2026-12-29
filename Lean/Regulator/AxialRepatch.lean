import AxialScope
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

variable {test : RecordTest}
  (hist : Schedule test s₁ s₂ R K t c τ cuts N β₀ k i v I₁ J₁ T')

include hist in
lemma Schedule.last {P : RecordTest} (h : Schedule.every P hist) : P i v J₁ := by
  cases hist with
  | start => exact h
  | next => exact h.2

theorem repatch (hc : 0 < c) (cb : c ≤ b) (ba : b ≤ a) (ad : a < d)
    (limit : ∀ j < i, cuts j ≤ c * scaleHigh s₂)
    (plan : Schedule (Recorded t a d k book) s₁ s₂ R K t a τ cuts N β₀ k i v I₁ J₁ T') :
    ∃ (J₂ : Laws v.grid) (T₂ : Profile v.grid)
      (new : Schedule (Recorded t c b k book) s₁ s₂ R K t c τ cuts N β₀ k i v I₁ J₂ T₂),
      Agrees t b J₂ J₁ ∧ Schedule.every (Localized t a b d k book) new := by
  induction plan with
  | start v e f tag =>
    have h : Agrees t b (Laws.start v.grid v.coupling k) (Laws.start v.grid v.coupling k) :=
      fun _ _ _ => rfl
    exact ⟨_,_,.start v e f (adapt_tag tag h cb ba ad),h,Or.inl ⟨rfl,rfl⟩⟩
  | @next i M β C A G F B I J T E W ε past e z w h₀ m tag ih =>
    obtain ⟨Y,T₂,new,h,y⟩ := ih fun j hj => limit j (by omega)
    have l := smaller_move m e hc (cb.trans ba) (limit i (by omega))
    have f := narrowed l cb
    have q := smaller_move m e (hc.trans_le cb) ba
      ((limit i (by omega)).trans (mul_le_mul_of_nonneg_right cb (positive_high s₂).le))
    have u := agreed_output q.returns h new.run.forget.identifies.2.1
      past.run.forget.identifies.2.1 h₀
    have g := (RecordedRun.next past.run e z w h₀ m tag).forget.identifies.2.2.1
    refine ⟨_,_,.next new e z w h₀ f (adapt_tag tag u cb ba ad),u,?_⟩
    exact ⟨y,Or.inr ⟨fun V a => Classical.byContradiction fun j => a.elim
      (fun n => n (absent h₀ V j))
      (fun n => n (absent_empty h₀ new.run.forget.identifies.2.1 V j)),_,u,g,tag⟩⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
