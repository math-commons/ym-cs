import TransitiveAngles
import LineCovariance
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

def identifies (D : Domain (fine l M)) (s : ℝ) (T : AnalyticHistory.Map (fine l M) M)
    (v : RealAngles M) (Z : Field (fine l M)) :=
  ∃ w, Related D s w (Link.angular s Z) ∧
    ∀ i, Scalar.value (T.rows i) v = (w i:ℂ)

include lifted ok in
theorem stationary_angles :
    ∀ᶠ v in 𝓝 (0 : RealAngles M), Box v →
      identifies D₂ (t/2) S v (B.center (lift (atField t (enter t v)))) := by
  filter_upwards [lifted D₂,ok.reads] with v a b hv
  obtain ⟨w,W,c,_⟩ := b hv
  have d := (a hv w _ c).self_of_nhds
  have hy : Box (0 : Slot l M → ℝ) := by simp [Box]
  obtain ⟨y,h₁,h₂⟩ := d hy
  rw [angleAt,injection_zero,show (0 : Space2 l M).ofLp = 0 from rfl,still] at h₁
  refine ⟨y,h₁,?_⟩
  intro i
  have o := ok.old (unitPoint v hv) i
  rw [joint_equality v _ hv hy] at o
  rw [← Scalar.read _ _ hv]
  exact o.symm.trans (h₂ i)

include p₀ lifted ok in
theorem stationary_fields :
    ∀ᶠ U in 𝓝 (1 : Field M),
      identifies D₂ (t/2) S (Link.angular (t/2) U) (B.center U) := by
  filter_upwards [(angle_tends (M := M) (half_pos p₀)).eventually
    (stationary_angles lifted ok D₂),enter_recovers p₀,Link.inside (t/2)] with U a b c
  have d := a c
  rw [b] at d
  exact d
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
