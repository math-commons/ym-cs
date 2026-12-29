import ClippedRotation
import CommonRate
import LocalWindows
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
open MeasureTheory YMCS.Vertices
variable {s₂ : Scale l m₁ H₁} {C₁ T₁ L₁ : ℝ}
  {P₁ : Parameters} [LinearOrder (Free l M)] (μ₁ : Measure Colour.Triple)
  [μ₁.IsAddHaarMeasure] (det : AnalyticHistory.Family M)
  (ready : TwoFields.Coarse.Ready s₂ C₁ P₁)

def additionAt (G : JointSource l M) (ready : TwoFields.Coarse.Ready s₂ C₁ P₁) :
    Addition M where
  rows := TwoFields.Coarse.freshFamily s₂ (TwoFields.corners l M) G μ₁ TwoFields.coordinates det P₁
  removed := TwoFields.Coarse.removed s₂ (TwoFields.corners l M) G μ₁ TwoFields.coordinates det P₁
  factor := TwoFields.factor s₂ (TwoFields.corners l M) G μ₁ TwoFields.coordinates det
    s₂.disk.data.pos ready.toTuning (TwoFields.unit_coordinates s₂.disk.data.pos M)

include inv old ht p₀ in
theorem one_addition (hl : 2 ≤ l.val)
    {G₀ : JointSource l M} (lp : LiftGerm B t (scaleHigh s₂) V L₂)
    (test : TestedRows s₁ B S V t (scaleHigh s₂) k₁ R K G₀ L₂)
    (meas : Interaction s₂ B S V t k₁ C₁ incoming G₁)
    (cost : AnalyticHistory.fits s₂.disk.data.pos det L₁)
    (cov : ∃ D, Invariant D (t/2) det) :
    let f := additionAt μ₁ det G₁ ready
    ∃ E, Tracks D₂ E (t/2) S ∧
      IntegralRow s₂.disk.data.pos (t/2) L₁ f.rows f.removed f.factor ∧
      Invariant E (t/2) f.rows := by
  obtain ⟨D,h⟩ := cov
  obtain ⟨E,x,y,z⟩ := rotation_near old p₀ D₂ ht inv s₂ lp test meas D
  have i : Invariant E (t/2) det := fun v w a => h _ _ (related_widen v x a)
  exact ⟨E,y,TwoFields.Coarse.common_rate s₂ _ G₁ μ₁ TwoFields.coordinates det
    s₂.disk.data.pos E meas.bounds ready (TwoFields.unit_coordinates _ M) cost i
    (z _ ready.toTuning) hl le_rfl⟩

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
