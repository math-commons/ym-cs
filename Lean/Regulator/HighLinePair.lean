import HighLineValue
import JointRotation
import SameBackground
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

variable (u₁ : AngleSlot M → ℝ) (x₁ : Slot l M → ℝ) (hu : Box u) (hx : Box x)
  (hu₁ : Box u₁) (hx₁ : Box x₁)
  (F₁ : TwoFields.Source l M (AngleSlot M)) (b₁ : ℝ)
open YMCS.RootCount HighLine
open YMCS.Vertices YMCS.OutputRow YMCS.Ward YMCS.PatchLaw
variable (s₁ : Scale l m D₁) (P₁ : Parameters)
  {A₁ : ℝ} (g : TwoFields.Anchors s₁ (TwoFields.corners l M) A₁ F₁)
  (a₁ : Tuning s₁ A₁ P₁)
  (O₁ : TwoFields.Rotation l M) (Y₁ : Modes l M)

variable [LinearOrder (Free l M)]

include g a₁ in
lemma coordinate_exponent (h₁ : TwoFields.allowedBall P₁ Y₁) :
    PatchLaw.exponent (TwoFields.input s₁ (TwoFields.corners l M) F₁)
      P₁ univ (decorated TwoFields.external TwoFields.coordinates
      (TwoFields.rebate s₁ (TwoFields.corners l M)) u) Y₁ =
    evaluateSource F₁ P₁.t u (atSource s₁ P₁ Y₁) hu (atSource_small s₁ P₁ Y₁ h₁ a₁) := by
  have w : background TwoFields.coordinates u = Conversion.coord (unitPoint u hu) := by
    funext i
    rw [background,← Scalar.read _ _ hu]
    exact TwoFields.read_coordinate (unitPoint u hu) i
  unfold decorated
  rw [w]
  exact TwoFields.full_exponent s₁ _ F₁ g a₁ _ (fun _ => (unitPoint u hu).le _) Y₁ h₁

def linePairs (D : Domain M) (s : ℝ) :=
  ∀ v w, Related D s v w → ∃ O : TwoFields.Rotation l M, ∀ X : Modes l M,
    let x := atSource s₁ P₁ X
    let y := atSource s₁ P₁ (TwoFields.turn O X)
    ∀ᶠ a : ℝ in 𝓝 0, ∀ hw : Box w, ∀ hv : Box v,
      ∀ p : Box (a • x), ∀ q : Box (a • y),
        Complex.exp (evaluateSource F₁ P₁.t w (a • x) hw p) =
        Complex.exp (evaluateSource F₁ P₁.t v (a • y) hv q)

include g a₁ in
theorem clipped_pairs {D : Domain M} {s : ℝ}
    (r : linePairs F₁ s₁ P₁ D s) :
    TwoFields.physicalPair s₁ (TwoFields.corners l M) F₁ TwoFields.coordinates D P₁ s := by
  intro v w y
  obtain ⟨O,h⟩ := r v w y
  let T : TwoFields.Rotation l M := fun i => (O i).symm
  refine ⟨T,fun X q => ?_⟩
  have d := TwoFields.turned T (P := P₁) q
  have e : TwoFields.turn O (TwoFields.turn T X) = X := by
    ext i
    simp [TwoFields.turn,T]
  have z := h (TwoFields.turn T X)
  dsimp only at z
  rw [e] at z
  erw [coordinate_exponent v y.1 F₁ s₁ P₁ g a₁ _ q,
      coordinate_exponent w y.2.1 F₁ s₁ P₁ g a₁ _ d]
  symm
  apply continue_source
  filter_upwards [z] with a f
  exact f y.2.1 y.1

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
