import RecoveredLevel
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

variable {G : Dens (fine l M)} {F : Dens M}
    {H₀ H₂ : YMCS.AnalyticHistory.Family M} {G₀ : JointSource l M}
    (geo : Geometry s₁ s₂ τ h D K R D₀ δ₀ J₀ ρ t b d₀ y k)
    (ht : 0 < τ) (upper : 0 < Λ)
    (cut : T₁.δ = cuts n) (limit : T₁.δ ≤ y)
    (temp : T₁.t = (Real.sqrt (β/l.val))⁻¹)
    (ready : TwoFields.Coarse.Ready s₂ (fixedCost s₁ k R K + T₀) T₁)


variable {E' : Branch l M β τ (candidate n t β A G)} {m₀ H₁' D₃ r₀ : ℝ}
  (old : Solved τ (fine l M) β C A)
  (core : AtCore B (candidate n t β A G) Q E' q m₀ H₁' r₀ D₃)
  (cover : Covers t q d) (margin : b < d)
  (rep : ReadsCenter B t Y) (pr : candidate n t β A G =ᶠ[𝓝 1] A)
  (spec : Spectral B t μ Λ ν θ hr Z) (pos : PositiveChart Λ θ Z V)
  (feed : Feeds s₁ s₂ B S t R K V L)
  (move₀ : Move s₁ s₂ R K t b T₁.t T₁.δ B E' W₀)
  (hess : HessianGerm B t Λ H₀) (jump₀ : Retained.Desired B t k H₂)
  (ok : TestedRows s₁ B S V t (scaleHigh s₂) k R K G₀ L)
  (i : ∀ x, YMCS.AnalyticHistory.fits s₂.disk.data.pos x T₀ →
    Interaction s₂ B S V t k (fixedCost s₁ k R K + T₀) x (G₀ + TwoFields.inserted x L))

include geo ht upper cut limit temp old core cover margin rep pr spec pos feed move₀ hess jump₀ ok i in
theorem integration_advances [LinearOrder (Free l M)] (L₀ : ℝ) :
    Advances s₁ s₂ R K t b d₀ τ cuts k n L₀ T₀
      (v := ⟨fine l M,β,C,A,G⟩) (w := ⟨M,β/l.val,Schur.step l M τ C,B.output,F⟩) S
      (addIncoming volume (H₀+H₂) G₀ L ready) := by
  intro x x' fit acc N₁ β₁ test state prove
  obtain ⟨I,J,T,past,input,c,p,income⟩ := state
  have e := past.forget.identifies.2.1.a
  have hb := (Schur.history (tower_properties (Slice.data old).2.1).1).1
  have w := temperature_sq l hb temp
  have z := T₁.tp.trans_le T₁.td
  have hy : 0 ≤ heat τ T₁.t := by have f := T₁.tp; unfold heat; positivity
  have mo : Move s₁ s₂ R K t b T₁.t (cuts n) B E' W₀ := cut ▸ move₀
  obtain ⟨q₀,j,a⟩ := geo.kernel
  obtain ⟨_,g⟩ := total_symmetry old e income p
  have u := total_feed ok g feed.1
  have b₁ := feed_preserves geo.gate rep pos feed
  have o := earns_history geo.gate cover core rep pr spec pos j a b₁ e
    (limit.trans_lt geo.cap) (i x fit).bounds ready move₀.returns geo.width margin
    hb w upper income u hess jump₀ input acc
  exact ⟨_,_,_,.next past T₁.tp (cut ▸ z) w hy mo
    (prove _ o.1 _ (next_unit p upper _) o.2),o.1,_,next_unit p upper _,o.2⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
