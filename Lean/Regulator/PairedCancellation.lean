import TwoDeterminants
/-! Cancellation is only at the displaced point. In particular, it
is never applied to the integrated constants. -/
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
variable (hb : 0 < β) (he : 0 < ε) (step : β*ε^2 = (l.val:ℝ))
    (gate : Gate t) (rep : ReadsCenter B t Y) (inc : GermPair A J k j c t N)
    (f : RepresentsFeed B t z k V S F₁ N)
    (g : RepresentsFeed B t z j V S F₂ N)
    (h : RepresentsFeed B t z 0 V S F₀ N)

lemma cancel_point {a w r s t x y z m : ℂ} (p : w ≠ 0) (q : r ≠ 0)
    (u : m * (1 * w * 1 * r * z) = (a * w * s * r * x) * (1 * w * t * r * y))
    (d : z ≠ 0) :
    m = a * w * (s*t) * r * (x*y/z) := by
  apply mul_right_cancel₀ (show 1 * w * 1 * r * z ≠ 0 by simp [p,q,d])
  rw [u]
  field_simp

include rep inc f in
lemma displaced_product :
    ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ), ∀ _ : Propagation.Box u,
      ∀ᶠ x in 𝓝 (0 : Slot l M → ℝ),
        moved J Y V t z τ ε u x * moved (model A 0 1 t N) Y V t z τ ε u x =
        moved (model A k c t N) Y V t z τ ε u x * moved (model A j 1 t N) Y V t z τ ε u x := by
  have q := inc.identity
  filter_upwards [f,center_agrees rep,(center_tends rep).eventually q.eventually_nhds]
    with v e a y hv
  obtain ⟨hw,W,d,_⟩ := e hv
  let O := HighForm.root W.symm
  rw [a hw] at y
  filter_upwards [((at_displaced _).comp (injection_small O z)).eventually y] with x lnk
  have identity : J (pushedField Y V t z v x) * model A 0 1 t N (pushedField Y V t z v x) =
      model A k c t N (pushedField Y V t z v x) * model A j 1 t N (pushedField Y V t z v x) := by
    rw [pushedField,high_agrees hw O d,a hw]
    exact lnk
  simp only [moved]
  linear_combination (Real.exp ((distance l M (readCenter Y t v) (expPoint t v) -
    distance l M (pushedField Y V t z v x) (expPoint t v)) / (τ * ε^2)) *
    (haarSin (readHigh V t z v x):ℂ) * restoreHigh z ε x)^2 * identity

include hb he step gate rep inc f g h in
theorem paired_germ :
    ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ), ∀ hu : Propagation.Box u,
      ∀ᶠ x in 𝓝 (0 : Slot l M → ℝ), moved J Y V t z τ ε u x =
        (c * Complex.exp (-(A (readCenter Y t u):ℂ)) * detPair k j (readCenter Y t u) *
          Complex.exp (oldAt S N (unitPoint u hu))) * response (joined F₁ F₂ F₀) ε u x := by
  filter_upwards [displaced_product (ε := ε) rep inc f,
    on_germ hb he step gate rep (signed_model (c := c)) f,
    on_germ hb he step gate rep (signed_model (c := 1)) g,
    on_germ hb he step gate rep (signed_model (c := 1)) h] with u a d e w hu
  filter_upwards [a hu,d hu,e hu,w hu,Propagation.boxes] with x y A₁ A₂ A₃ hx
  rw [A₁,A₂,A₃,det_zero] at y
  rw [response_exp ε hu hx]
  exact cancel_point (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) y (Complex.exp_ne_zero _)

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
