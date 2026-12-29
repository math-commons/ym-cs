import PairedAnchors
/-! The same rotation of the whitened triples works in the three
signed tests. Intersect their real neighborhoods before clipping. -/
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

include inv p₀ ht old o₁ lifted in
theorem joint_rotation [LinearOrder (Free l M)]
    (f : RepresentsFeed B t (scaleHigh s₂) k V S F₁ N)
    (g : RepresentsFeed B t (scaleHigh s₂) j V S F₂ N)
    (h : RepresentsFeed B t (scaleHigh s₂) 0 V S F₀ N)
    (a : TwoFields.Anchors s₂ (TwoFields.corners l M) C₁ (joined F₁ F₂ F₀))
    (D₅ : Domain M) :
    ∃ E : Domain M, E.carrier ⊆ D₅.carrier ∧ Tracks D₂ E (t/2) S ∧
      ∀ P : Parameters, Tuning s₂ C₁ P →
        TwoFields.physicalPair s₂ (TwoFields.corners l M) (joined F₁ F₂ F₀)
          TwoFields.coordinates E P (t/2) := by
  obtain ⟨D,r⟩ := align_centers old p₀ lifted o₁ D₂ ht
  have y := (read_fields p₀ f).and ((read_fields p₀ g).and (read_fields p₀ h))
  let E : Domain M := ⟨_,inter_mem D₅.near (inter_mem D.near y)⟩
  have n : E.carrier ⊆ D.carrier := fun _ w => w.2.1
  refine ⟨E,fun _ w => w.1,(r.restrict D₂ n).1,?_⟩
  intro P w
  apply clipped_pairs _ _ _ a w
  rintro _ _ ⟨hu,hv,g,U,b,c,rfl,rfl⟩
  refine ⟨Slice.high l M g,fun X => ?_⟩
  dsimp only
  have p := local_ray D₂ inv r s₂ P b.2.1 c.2.1 b.2.2.1 c.2.2.1 hv hu X
  have q := local_ray D₂ inv r s₂ P b.2.1 c.2.1 b.2.2.2.1 c.2.2.2.1 hv hu X
  have z := local_ray D₂ inv r s₂ P b.2.1 c.2.1 b.2.2.2.2 c.2.2.2.2 hv hu X
  filter_upwards [p,q,z] with d e j k _ _ hx hy
  rw [source_exp,source_exp]
  exact congrArg₂ (· / ·) (congrArg₂ (· * ·) (e hx hy) (j hx hy)) (k hx hy)

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
