import OrbitStep
import RouteCore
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


/-- Record the analytic data alongside the physical window. The harmless
new choice of action on each level is an analytic representative of the
actual germ. No formula outside the comparison patch is used. -/
structure Move (s₁ s₂ : Scale l m₁ H₁) (R K t b ε δ : ℝ) (B : Branch l M β τ A)
    (E : Branch l M β τ P) (W₀ : Comparison.Window l M) : Prop where
  returns : Returns E W₀ t b ε δ
  data : ∃ q d m H r D Q, ∃ r₁, ∃ h : 0 ≤ r₁, ∃ Y Z V L S μ Λ ν θ,
    P =ᶠ[𝓝 1] A ∧ AtCore B P Q E q m H (r/4) D ∧
    Gate t ∧ Covers t q d ∧ b < d ∧ δ ≤ b * scaleHigh s₂ ∧
    ReadsCenter B t Y ∧ Spectral B t μ Λ ν θ h Z ∧
    PositiveChart Λ θ Z V ∧ Feeds s₁ s₂ B S t R K V L ∧
    Preserves Y V L t (scaleHigh s₂)

variable {s W Λ₀ r₁ : ℝ} {h₁ : 0 ≤ r₁}

theorem make_move (p : 0 < ε) (hm : 0 < m) (hh : 0 < H)
    (gate : Gate t) (cover : Covers t q d) (hb : b < d)
    (y : 0 < b) (cap : δ ≤ b * scaleHigh s₂)
    (f : Safety l m H (s/4) W q δ)
    (core : AtCore B P Q E q m H (s/4) W)
    (pr : P =ᶠ[𝓝 1] A)
    (rep : ReadsCenter B t Y) (spec : Spectral B t μ Λ₀ ν θ h₁ Z)
    (pos : PositiveChart Λ₀ θ Z V) (feed : Feeds s₁ s₂ B S t R K V L) :
    ∃ W₀, Move s₁ s₂ R K t b ε δ B E W₀ := by
  have k := feed_preserves gate rep pos feed
  obtain ⟨U,j⟩ := closed_domains gate cover core rep pr spec hm hh hb pos k f
    (positive_high s₂) p y cap
  exact ⟨U,j,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pr,core,gate,cover,hb,cap,
    rep,spec,pos,feed,k⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
