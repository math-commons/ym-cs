import ComparedRays
import InteractingMasks
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)

namespace Moving
variable (i j k : Slot l M)

variable {m Λ D₁ q J₀ : ℝ}

open YMCS.Ward Conversion
variable {m₁ H₁ : ℝ} {s₁ : Scale l m₁ H₁} {k₁ : ℤ} {z : ℝ}
  {S : AnalyticHistory.Map (fine l M) M} {V : SeriesMat l M}
  {G₁ : JointSource l M} {L₂ : JointLift l M}
  {B : Branch l M β τ A} (p₀ : 0 < t)
  (lifted : LiftGerm B t z V L₂) (ok : TestedRows s₁ B S V t z k₁ R K G₁ L₂)
  (D₂ : Domain (fine l M))
variable {D₃ : Domain M}
  (ht : 0 < τ)
variable {incoming : AnalyticHistory.Family (fine l M)}
  (inv : Invariant D₂ (t/2) incoming)
  (tied : AlignedCenters B S D₂ D₃ (t/2))
  (germ : RepresentsFeed B t z k₁ V S G₁ incoming)
variable (s₂ : Scale l m₁ H₁) (P₁ : YMCS.Vertices.Parameters)

variable {C₁ : ℝ} [LinearOrder (Free l M)]

include inv p₀ ht old in
theorem rotation_near {G₀ : JointSource l M}
    (lp : LiftGerm B t (scaleHigh s₂) V L₂)
    (test : TestedRows s₁ B S V t (scaleHigh s₂) k₁ R K G₀ L₂)
    (meas : Interaction s₂ B S V t k₁ C₁ incoming G₁)
    (D₅ : Domain M) :
    ∃ E : Domain M, E.carrier ⊆ D₅.carrier ∧ Tracks D₂ E (t/2) S ∧
      ∀ P : YMCS.Vertices.Parameters, Tuning s₂ C₁ P →
        TwoFields.physicalPair s₂ (TwoFields.corners l M) G₁ TwoFields.coordinates E P (t/2) := by
  obtain ⟨D,a⟩ := align_centers old p₀ lp test D₂ ht
  have y := read_fields p₀ (meas.germ D₂ inv)
  let E : Domain M := ⟨_,inter_mem D₅.near (inter_mem D.near y)⟩
  have n : E.carrier ⊆ D.carrier := fun _ h => h.2.1
  refine ⟨E,fun _ h => h.1,(a.restrict D₂ n).1,?_⟩
  intro P w
  apply clipped_pairs _ _ _ meas.bounds w
  rintro _ _ ⟨hu,hv,g,U,b,c,rfl,rfl⟩
  refine ⟨Slice.high l M g,fun X => ?_⟩
  dsimp only
  filter_upwards [local_ray D₂ inv a s₂ P b.2.1 c.2.1 b.2.2 c.2.2 hv hu X] with t h _ _
  exact h

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
