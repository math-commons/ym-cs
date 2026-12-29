import StationaryPayment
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

variable {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I] {p : I}
variable {f : I → AngleSlot M → ℝ} {g : I → Slot l M → ℝ}
  {J : Field (fine l M) → ℂ}
variable {G : JointSource l M}

variable {k : ℤ} {c : ℂ} {U : Field (fine l M)} {W : Field M}
    {O : Op l M} {S : YMCS.AnalyticHistory.Map (fine l M) M}
    {N : YMCS.AnalyticHistory.Family (fine l M)}


variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ} {G₁ : JointSource l M}
    {D' : Domain (fine l M)}

open Comparison MeasureTheory YMCS.Vertices
variable {W₀ : Comparison.Window l M} {T : Parameters}
  {μ ν θ d₀ q₀ ξ : ℝ}
  (gate : Gate t) (cover : Covers t q d)
  (core : AtCore B P Q E q m H r D)
  (rep : ReadsCenter B t Y) (pr : P =ᶠ[𝓝 1] A)
  (spec : Spectral B t μ Λ ν θ hr Z) (pos : PositiveChart Λ θ Z V)

open YMCS.Occurrence YMCS.OutputRow TwoFields.Coarse Comparison.Window
variable [LinearOrder (Free l M)]
  (j : GoodKernel l q₀) (c₀ : Covers t q₀ d₀)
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
    {L₀ : ℝ} {G₀ : JointSource l M}

variable (hb : 0 < β) (step : β*T.t^2 = (l.val:ℝ)) (upper : 0 < Λ)
    (density : DensityGerm A J k c t N)
    (feed : RepresentsFeed B t (scaleHigh s₂) k V S G N)
    (hess : HessianGerm B t Λ H₀) (jump₀ : Retained.Desired B t k H₂)


def scalarNext (c : ℂ) (l : ℕ+) (M : Shape) (τ Λ : ℝ) (T : Parameters) (a : ℂ) :=
  (commonUnit l M τ Λ T:ℂ) * c * Complex.exp a

omit [LinearOrder (Free l M)] in
lemma next_unit (p : c ≠ 0) (e : 0 < Λ) (a : ℂ) :
    scalarNext c l M τ Λ T a ≠ 0 :=
  mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (common_positive T l M τ e).ne') p)
    (Complex.exp_ne_zero _)

include gate cover core rep pr spec pos j c₀ a adm cap bound ready win width margin
    hb step upper density feed hess jump₀ in
theorem earns_history (input : PatchLive J t d₀)
    (acc : Accounts s₂.disk.data.pos (t/2) L₀ S N (additionAt volume (H₀+H₂) G ready) N') :
    let F := W₀.cut.applyK (heat τ T.t) J
    let z := dropped S N + (additionAt volume (H₀+H₂) G ready).removed
    PatchLive F t d₀ ∧ DensityGerm B.output F k (scalarNext c l M τ Λ T z) t N' := by
  have h := feed_germ hb T.tp step gate rep density feed bound
  refine ⟨live_output gate cover core rep pr spec pos j c₀ a adm h cap bound ready
    win width margin input,?_⟩
  have w := stationary_payment gate cover core rep pr bound hb step upper density feed hess jump₀
  have d₁ : ∀ᶠ v in 𝓝 (0:AngleSlot M → ℝ), ‖v‖ < d₀ :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by simpa using c₀.1))
  filter_upwards [w,(angle_tends (half_pos gate.pos)).eventually d₁,exp_recovers gate]
    with U f g y
  have hu := unit_box (g.trans c₀.2.1).le
  have z := exact_output gate cover core rep pr spec pos j c₀ a adm h cap bound ready
    win width margin input.1 g
  rw [y,f hu] at z
  have o := history_accounts bound ready hu acc
  dsimp only at o
  rw [Complex.exp_add] at o
  dsimp only [scalarNext]
  rw [z,Complex.exp_add (-(B.output U:ℂ))]
  linear_combination -((commonUnit l M τ Λ T:ℂ) * c * Complex.exp (-(B.output U:ℂ)) *
    determinant k U) * o

end
end YMCS.Torus.Vacuum.Slice.Continuation
