import StationaryAlignment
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

include inv tied in
theorem equal_old {v w : RealAngles M} (a : Related D₃ (t/2) v w) :
    oldAt S incoming (unitPoint v a.1) = oldAt S incoming (unitPoint w a.2.1) := by
  obtain ⟨x,y,d,e,f⟩ := tied.1 _ _ a
  refine sum_congr rfl fun i _ => ?_
  change evaluate (Scalar.realTest v a.1) _ = evaluate (Scalar.realTest w a.2.1) _
  rw [Scalar.read,Scalar.read,follow S _ a.1 d.1 e,follow S _ a.2.1 d.2.1 f]
  exact inv _ _ d i

def readsField (_B : Branch l M β τ A) (S : AnalyticHistory.Map (fine l M) M)
    (G : JointSource l M) (Y : AnalyticHistory.Family (fine l M))
    (k : ℤ) (t z : ℝ) (v : RealAngles M) (hv : Box v) (W : Field M) (Z : Field (fine l M)) :=
  ∃ W₁ : Form (bare l M τ (normalizedAction β A) W Z),
    ∀ᶠ x : Slot l M → ℝ in 𝓝 0, ∀ hx : Box x, ∀ b,
      Complex.exp (oldAt S Y (unitPoint v hv) + evaluateSource G b v x hv hx) =
      pairedValue W Z W₁ k t b z Y x

include p₀ germ in
theorem read_fields :
    ∀ᶠ U in 𝓝 (1 : Field M), ∀ hv : Box (Link.angular (t/2) U),
      readsField B S G₁ incoming k₁ t z _ hv U (B.center U) := by
  filter_upwards [(angle_tends (M := M) (half_pos p₀)).eventually germ,
    enter_recovers p₀] with U a b hv
  obtain ⟨hw,W,_,f⟩ := a hv
  have y : readsField B S G₁ incoming k₁ t z _ hv
      (lift (atField t (enter t (Link.angular (t/2) U))))
      (B.center (lift (atField t (enter t (Link.angular (t/2) U))))) := ⟨W,f⟩
  rwa [b] at y

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
