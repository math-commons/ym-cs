import PairPayment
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
variable {B : Branch l M β τ A} {r₁ : ℝ} {hr : 0 ≤ r₁}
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
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence Retained
namespace Combined
variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ}
  {S : YMCS.AnalyticHistory.Map (fine l M) M}
  {k j : ℤ} {c : ℂ} {C₁ T₀ L₀ : ℝ} {T₁ : Parameters}
  {N : YMCS.AnalyticHistory.Family (fine l M)}
  {G₁ G₂ G₀ : JointSource l M}
variable {J : Field (fine l M) → ℂ}
    {F₁ F₂ F₀ : JointSource l M} {D' : Domain (fine l M)}
variable {G : JointSource l M}
open Comparison MeasureTheory YMCS.Vertices
variable {W₀ : Comparison.Window l M} {T : Parameters}
  {μ ν θ d₀ q₀ ξ : ℝ}
  (gate : Gate t) (cover : Covers t q d)
  (core : AtCore B P Q E q m H r D)
  (rep : ReadsCenter B t Y) (pr : P =ᶠ[𝓝 1] A)
  (spec : Spectral B t μ Λ ν θ hr Z) (pos : PositiveChart Λ θ Z V)

open YMCS.Occurrence YMCS.OutputRow TwoFields.Coarse Comparison.Window
variable [LinearOrder (Free l M)]
  (kr : GoodKernel l q₀) (c₀ : Covers t q₀ d₀)
  (a : Preserves Y V L t (scaleHigh s₂))
  (adm : Slice.Admitted J) (ana : PatchAnalytic J t d₀)
  (inc : Unnormalized J Y V G t (scaleHigh s₂) τ T.t)
  (cap : T.δ < d₀ * scaleHigh s₂)
  (bound : TwoFields.Anchors s₂ (TwoFields.corners l M) ξ G)
  (ready : TwoFields.Coarse.Ready s₂ ξ T)

variable (win : Returns E W₀ t b T.t T.δ)
    (width : d₀ ≤ b) (margin : b < d)

open YMCS.Ward
variable {H₀ H₁' H₂ N' : YMCS.AnalyticHistory.Family M}

variable (hb : 0 < β) (step : β*T.t^2 = (l.val:ℝ)) (upper : 0 < Λ)
    (density : GermPair A J k j c t N)
    (fa : RepresentsFeed B t (scaleHigh s₂) k V S F₁ N)
    (fb : RepresentsFeed B t (scaleHigh s₂) j V S F₂ N)
    (fc : RepresentsFeed B t (scaleHigh s₂) 0 V S F₀ N)
    (hess : HessianGerm B t Λ H₀) (jump₀ : Payment B t k j H₂)

include gate cover core rep pr spec pos kr c₀ a adm cap bound ready win width margin
    hb step upper density fa fb fc hess jump₀ in
theorem earns_pair (eq : G = joined F₁ F₂ F₀) (input : PatchLive J t d₀)
    (acc : Accounts s₂.disk.data.pos (t/2) L₀ S N (additionAt volume (H₀+H₂) G ready) N') :
    let F := W₀.cut.applyK (heat τ T.t) J
    let z := dropped S N + (additionAt volume (H₀+H₂) G ready).removed
    PatchLive F t d₀ ∧ GermPair B.output F k j (scalarNext c l M τ Λ T z) t N' := by
  subst G
  have h := rest_pair hb T.tp step gate rep density fa fb fc bound
  refine ⟨live_output gate cover core rep pr spec pos kr c₀ a adm h cap bound ready
    win width margin input,?_⟩
  have w := both_payment gate cover core rep pr bound hb step upper density fa fb fc hess jump₀
  have d₁ : ∀ᶠ v in 𝓝 (0:AngleSlot M → ℝ), ‖v‖ < d₀ :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by simpa using c₀.1))
  filter_upwards [w,(angle_tends (half_pos gate.pos)).eventually d₁,exp_recovers gate]
    with U f g y
  have hu := unit_box (g.trans c₀.2.1).le
  have z := exact_output gate cover core rep pr spec pos kr c₀ a adm h cap bound ready
    win width margin input.1 g
  rw [y,f hu] at z
  have o := history_accounts bound ready hu acc
  dsimp only at o
  rw [Complex.exp_add] at o
  dsimp only [scalarNext]
  rw [z,Complex.exp_add (-(B.output U:ℂ))]
  linear_combination -((commonUnit l M τ Λ T:ℂ) * c * Complex.exp (-(B.output U:ℂ)) *
    detPair k j U) * o

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
