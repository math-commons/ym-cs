import PairedRotation
/-! A single new expectation at the combined source, with one incoming
budget. The three signed tests certify symmetry of this integrand. -/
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
variable {D₂ : Domain (fine l M)} (p₀ : 0 < t) (ht : 0 < τ)
    (old : Solved τ (fine l M) β C A) (inv : Invariant D₂ (t/2) N)
    {F₁ F₂ F₀ : JointSource l M}
    (o₁ : TestedRows s₁ B S V t (scaleHigh s₂) k R K G₁ L)
    (o₂ : TestedRows s₁ B S V t (scaleHigh s₂) j R K G₂ L)
    (o₀ : TestedRows s₁ B S V t (scaleHigh s₂) 0 R K G₀ L)
    (lifted : LiftGerm B t (scaleHigh s₂) V L)

include old ht p₀ o₁ o₂ o₀ lifted in
theorem joint_supply [LinearOrder (Free l M)] (hl : 2 ≤ l.val)
    (eq : s₂.r = s₁.r) (p : 0 ≤ T₀)
    (le : fixed s₁ k j R K ≤ C₁)
    (ready : TwoFields.Coarse.Ready s₂ (C₁ + T₀) T₁)
    {det : YMCS.AnalyticHistory.Family M}
    (cost : YMCS.AnalyticHistory.fits s₂.disk.data.pos det L₀)
    (cov : ∃ D, Invariant D (t/2) det) :
    Supplies s₂.disk.data.pos (t/2) T₀ L₀ S
      (addIncoming volume det (joined G₁ G₂ G₀) L ready) := by
  intro x fit D h
  obtain ⟨E,y⟩ := cov
  have r := joint_cost eq o₁ o₂ o₀ p fit
  have a : TwoFields.Anchors s₂ (TwoFields.corners l M) (C₁+T₀)
      (joined G₁ G₂ G₀ + TwoFields.inserted x L) :=
    ⟨fun i => (r.price i).trans (add_le_add_left le _),r.starts⟩
  have b := a
  rw [join_once] at b
  obtain ⟨H,u,f,g⟩ := joint_rotation p₀ ht old h o₁ lifted
    (o₁.feed x D lifted h) (o₂.feed x D lifted h) (o₀.feed x D lifted h) b E
  have i : Invariant H (t/2) det := fun v _ r => y _ _ (related_widen v u r)
  have e := g T₁ ready.toTuning
  rw [← join_once] at e
  exact ⟨H,f,TwoFields.Coarse.common_rate s₂ _ _ volume TwoFields.coordinates det
    s₂.disk.data.pos H a ready (TwoFields.unit_coordinates _ M) cost i e hl le_rfl⟩

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
