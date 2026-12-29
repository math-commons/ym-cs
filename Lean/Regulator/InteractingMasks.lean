import FeedIdentity
import CoarseIntegral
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


open Conversion
variable (A₀ : Frame.Chart) {κ z s₀ d₀ : ℝ} (ht : 0 < t) (lt : t ≤ ρ)
  (a : 0 < η) (o : Window l r D D₀ R η)
  (j₀ : 0 ≤ J₀) (er : J₀*t ≤ 1)

variable (T : Fields M) (U₀ : Fields (fine l M))
  (it : ConversionAt Angular.test (t/2) T) (ou : ConversionAt Angular.undo t U₀)
  (ds : Disk t J₀)
  (X : Displacement l M) (V : SeriesMat l M)
  (noise : Budget A₀ l r D R E J₀ Λ q t η z)
  (rawBound : Rows loc (rawMark l M) hr (sizeAt l r D R E t) Y)
  (matrix : KernelRows.Rows (geo l M hr) V (rootRate l r Λ q))
  (hs : 0 ≤ s₀) (dr : s₀ ≤ r*(1/l.val))

variable {A₀ T X V h B}
  (g : Prepared A₀ h D R E J₀ Λ q t η z T (rawSeries B t η X) V)
  (hu : Box u) (hx : Box x)
  (hw : Box (enter t u))
  (point : ∀ j, evaluate (unitPoint (enter t u) hw) (rawSeries B t η X j) =
               (selected B (atField t (enter t u)) j.1 j.2:ℂ))
  (O : Op l M)
  (ev : Jacobian.read (unitPoint (enter t u) hw) V = mat O)

variable (k₁ : ℤ) {m₁ H₁ : ℝ} (s₁ : Scale l m₁ H₁)
  (X₀ : Displacement l M)

variable {s₁} (A₁ : Setup l r s₁)
  (room : Room A₁ D R E Λ q t z)
  (L₁ : Site (fine l M) → Series (Letter l M))

variable {P U U₀} {S : AnalyticHistory.Map (fine l M) M}
  {Z : SeriesMat l M}
  (dis : Displaced A₀ B H P U X T U₀ S Z V h D R K E J₀ ρ t η m Λ q z)
  (bound : RelativeBound s₁ k₁ L₁)
  (value : RelativeRows (η := η) (X := X) B t z k₁ V L₁)

variable (cen : ReadsCenter B t (rawSeries B t η X))

variable (s₂ : Scale l m₁ H₁) (eq : s₂.r = s₁.r)
  {G₁ : JointSource l M} {L₂ : JointLift l M}
  (ok : TestedRows s₁ B S V t z k₁ R K G₁ L₂)
  {C₁ : ℝ} (incoming : AnalyticHistory.Family (fine l M))
  (non : 0 ≤ C₁) (fit : AnalyticHistory.fits s₂.disk.data.pos incoming C₁)

variable (D₂ : AnalyticHistory.Domain (fine l M))
  (lifted : LiftGerm B t z V L₂)
  (inv : AnalyticHistory.Invariant D₂ (t/2) incoming)

open MeasureTheory YMCS.Vertices
open TwoFields.Coarse
variable {s₂ k₁} (P₁ : Parameters)
  (ready : TwoFields.Coarse.Ready s₂ (fixedCost s₁ k₁ R K+C₁) P₁)

def JointEstimate (s₂ : Scale l m₁ H₁) (G : JointSource l M)
    (C₁ : ℝ) (P₁ : Parameters) (a : TwoFields.Coarse.Ready s₂ C₁ P₁) :=
  let q := TwoFields.corners l M
  ∀ [LinearOrder (Free l M)], ∀ μ : Measure Colour.Triple, ∀ [μ.IsAddHaarMeasure],
    (∀ j : Free l M,
      ∑ T, cost (w (TwoFields.Coarse.place q) (Slice.rate_pos s₂).le (YMCS.JointMasks.frame TwoFields.Coarse.root j T))
        (YMCS.JointMasks.joint (weighted s₂ q G) P₁ μ TwoFields.external (multiplier s₂ q) j T)
          ≤ (P₁.t/P₁.u)^2) ∧
    ∀ (u : AngleSlot M → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (T : Finset (Free l M)),
      YMCS.Occurrence.actual (weighted s₂ q G) P₁ μ T
        (YMCS.TaylorLog.decorate TwoFields.external u (multiplier s₂ q)) =
          TwoFields.integralAt s₂ G a.toTuning u hu T μ

structure Interaction (s₂ : Scale l m₁ H₁) (B : Branch l M β τ A)
    (S : AnalyticHistory.Map (fine l M) M) (V : SeriesMat l M) (t : ℝ) (k₁ : ℤ)
    (C₁ : ℝ) (incoming : AnalyticHistory.Family (fine l M)) (G : JointSource l M) : Prop where
  bounds : TwoFields.Anchors s₂ (TwoFields.corners l M) C₁ G
  integrals : ∀ P, ∀ a : TwoFields.Coarse.Ready s₂ C₁ P, JointEstimate s₂ G C₁ P a
  germ : ∀ D : Domain (fine l M), Invariant D (t/2) incoming →
    RepresentsFeed B t (scaleHigh s₂) k₁ V S G incoming

include ok eq non fit lifted in
theorem TestedRows.interact (a : scaleHigh s₂ = z) :
    Interaction s₂ B S V t k₁ (fixedCost s₁ k₁ R K+C₁) incoming
      (G₁ + TwoFields.inserted incoming L₂) := by
  have c := ok.insertion eq incoming non fit
  refine ⟨c,?_,?_⟩
  · intro P a
    unfold JointEstimate
    intro q _ μ _
    exact ⟨TwoFields.Coarse.joint_cost s₂ _ _ μ c a,
      fun u hu T => TwoFields.Coarse.read s₂ _ _ c a u hu T μ⟩
  intro D h
  rw [a]
  exact ok.feed incoming D lifted h
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
