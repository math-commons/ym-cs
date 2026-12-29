import HistoryFactor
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

variable {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I] {p : I}
variable {f : I → AngleSlot M → ℝ} {g : I → Slot l M → ℝ}
  {J : Field (fine l M) → ℂ}
variable {G : JointSource l M}

variable {k : ℤ} {c : ℂ} {U : Field (fine l M)} {W : Field M}
    {O : Op l M} {S : YMCS.AnalyticHistory.Map (fine l M) M}
    {N : YMCS.AnalyticHistory.Family (fine l M)}


variable {s₁ s₂ : Scale l m H} {R : ℝ} {G₁ : JointSource l M}
    {D' : Domain (fine l M)}

open Comparison MeasureTheory YMCS.Vertices
variable {W₀ : Comparison.Window l M} {T : Parameters}
  {μ ν θ d₀ q₀ ξ : ℝ}
  (gate : Gate t) (cover : Covers t q d)
  (core : AtCore B P Q E q m H r D)
  (rep : ReadsCenter B t Y) (pr : P =ᶠ[𝓝 1] A)
  (spec : Spectral B t μ Λ ν θ hr Z) (pos : PositiveChart Λ θ Z V)


open YMCS.Ward
variable {H₀ : YMCS.AnalyticHistory.Family M}
def HessianGerm (B : Branch l M β τ A) (t Λ : ℝ) (H₀ : YMCS.AnalyticHistory.Family M) :=
  ∀ᶠ U in 𝓝 (1 : Field M),
    ∃ W : Form (Slice.bare l M τ (normalizedAction β A) U (B.center U)),
      Normalizes H₀ (Link.angular (t/2) U) Λ W.op

include gate cover core pr in
theorem price_germ (k : HessianGerm B t Λ H₀) :
    ∀ᶠ U in 𝓝 (1 : Field M),
      let u := Link.angular (t/2) U
      ∃ W : Form (Slice.bare l M τ (normalizedAction β A) U (B.center U)),
        Normalizes H₀ u Λ W.op ∧ modelFactor E t T u = common volume W T.t (T.δ/T.t) := by
  have y : ∀ᶠ v in 𝓝 (1:Field (fine l M)), P v = A v := pr
  have d₁ : ∀ᶠ v in 𝓝 (0:AngleSlot M → ℝ), ‖v‖ < d :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by simpa using cover.1))
  filter_upwards [k,core.germ,(Slice.center_tends B).eventually y.eventually_nhds,
    (angle_tends (half_pos gate.pos)).eventually d₁,exp_recovers gate] with V₁ hk eq a s h
  obtain ⟨W',w⟩ := hk
  refine ⟨W',w,?_⟩
  let v := Link.angular (t/2) V₁
  have ac : lift (angleInput t v) = V₁ := (angle_field gate cover s).trans h
  have q' : ∃ U : Form (leftAction B (angleInput t v)), U.op = W'.op := by
    unfold leftAction
    rw [ac]
    exact ⟨W',rfl⟩
  obtain ⟨U,e⟩ := q'
  have q₁ := hess_compare gate cover core s U (by rwa [h])
    (by rw [h]; exact (at_displaced _).eventually a)
  unfold modelFactor
  rw [← q₁,e,h,eq]
  rfl

end
end YMCS.Torus.Vacuum.Slice.Continuation
