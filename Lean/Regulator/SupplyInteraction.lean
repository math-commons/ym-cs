import RegulatorAddition
import UniformFeed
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

def addIncoming (G : JointSource l M) (L : JointLift l M)
    (a : TwoFields.Coarse.Ready s₂ C₁ P₁) (x : AnalyticHistory.Family (fine l M)) :=
  additionAt μ₁ det (G + TwoFields.inserted x L) a

include old ht p₀ in
theorem Feeds.supply
    (hl : 2 ≤ l.val)
    (f : Feeds s₁ s₂ B S t R K V L₂)
    (k₁ : ℤ) (non : 0 ≤ T₁)
    (a : TwoFields.Coarse.Ready s₂ (fixedCost s₁ k₁ R K + T₁) P₁)
    (cost : AnalyticHistory.fits s₂.disk.data.pos det L₁)
    (cov : ∃ D, Invariant D (t/2) det) :
    ∃ G₀, TestedRows s₁ B S V t (scaleHigh s₂) k₁ R K G₀ L₂ ∧
      Supplies s₂.disk.data.pos (t/2) T₁ L₁ S (addIncoming μ₁ det G₀ L₂ a) ∧
      ∀ x, AnalyticHistory.fits s₂.disk.data.pos x T₁ →
        Interaction s₂ B S V t k₁ (fixedCost s₁ k₁ R K + T₁) x
          (G₀ + TwoFields.inserted x L₂) := by
  obtain ⟨G₀,test,w⟩ := f.2 k₁
  refine ⟨G₀,test,?_,w T₁ non⟩
  intro x h D d
  exact one_addition old p₀ D ht d μ₁ det a hl f.1 test (w T₁ non x h) cost cov

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
