import UncutRate
import CapReduction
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

variable {C₀ c₀ t₀ P₀ γ r₀ ρ₀ : ℝ}
variable (plan : Schedule test s₁ s₂ R K t c τ cuts N β₀ k i v I₁ J₁ T')

/-- The deterministic implication required on each of the actual
windows, including any additional output test. -/
def Schedule.admits (r₀ ρ₀ : ℝ) :
    ∀ {i v I₁ J₁ T'}, Schedule test s₁ s₂ R K t c τ cuts N β₀ k i v I₁ J₁ T' → Prop
  | _,_,_,_,_,.start .. => True
  | _,_,_,_,_,.next (W₀ := W) past _ _ _ _ _ _ =>
    Schedule.admits r₀ ρ₀ past ∧ Forest.Forward W.cut r₀ ρ₀

lemma heat_step (e : 0 < ε) (j : 0 < τ) (w : β*ε^2 = l.val) :
    heat τ ε = β/l.val/τ := by
  unfold heat
  have h : (0:ℝ) < l.val := by positivity
  field_simp
  nlinarith only [w]

include plan in
theorem Schedule.chain (j : 0 < τ) (p : Schedule.admits r₀ ρ₀ plan) :
    Forest.ForwardHistory l τ r₀ ρ₀ k i v.coupling (Laws.start N β₀ k) I₁ J₁ := by
  induction plan with
  | start v a e _ =>
    subst N β₀
    exact .bare _ _
  | @next i M β C A G F B I J T E W ε past e _ w h _ _ ih =>
    have k₀ := ih p.1
    refine .next ?_ W.cut h (heat_step e j w) p.2
    have pl : (0:ℝ) < l.val := by positivity
    simpa only [mul_div_cancel₀ _ pl.ne'] using k₀

/-- No condition is imposed on the bare grid. -/
def BallTest (C₀ c₀ t₀ : ℝ) : RecordTest :=
  fun i v J => 0 < i →
    Forest.Wide v.grid ∧
    Forest.LinkBall J.e v.coupling C₀ (t₀+2*c₀^2) ∧
    Forest.LinkBall J.p v.coupling C₀ (t₀+2*c₀^2)

include plan in
theorem Schedule.ball_pair (h : Schedule.every (BallTest C₀ c₀ t₀) plan) (e : 0 < i) :
    Forest.BallPair J₁ v.coupling C₀ c₀ t₀ := by
  obtain ⟨a,b,d⟩ := plan.last h e
  exact ⟨a,plan.run.forget.realized.1.canonical.1,b,d⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
