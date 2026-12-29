import RealizedMotion
import SpectralCriterion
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

open Conversion Smoothing.MatrixData Criterion VacuumDensity Inputs

/-- The chart is universal. The ratio bounds the physical fluctuation
radius divided by the classical radius before specifying any depth. -/
def CommonMotion (l : ℕ+) (τ : ℝ) :=
  ∃ (A₀ : Frame.Chart), ∃ α D J δ m Λ D₁ E q, 0 < α ∧ 0 ≤ D ∧ 0 ≤ J ∧ 0 < δ ∧ δ ≤ 1/4 ∧
  ∀ r, ∀ h : 0 < r, r ≤ α →
    (∃ E, Roots l τ r E ∧ D = E*E) ∧ Inverses l τ r D ∧
    ∃ R D₀ σ b₀ κ, 0 < κ ∧ 1 ≤ R ∧ 0 ≤ D₀ ∧ 0 < σ ∧ 0 < b₀ ∧ b₀ ≤ 1 ∧
    ∀ a, ∀ ha : 0 < a, a ≤ r →
    ∀ c, 0 ≤ c → ∀ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) →
    ∃ (K : ℝ) (H : ℕ), 0 < K ∧ 0 < H ∧
      ∀ᶠ ρ in 𝓝[>] (0:ℝ), Fits R D₀ δ σ ρ ∧ EveryWindow l a R J δ ρ c (d H) H ∧
      Chosen l τ h D K R D₀ ρ m Λ D₁ E q ∧
      ∀ b, 0 < b → b ≤ b₀ →
      let t := (ρ*σ)*b
      0 < t ∧ t ≤ ρ ∧ Disk t J ∧ ResponseAt l τ h D K R D₀ δ ρ t ∧
      TransitionAt l τ h ha D K R D₀ δ J ρ t ∧
      EveryStep l τ h D K R D₀ δ ρ t m Λ D₁ E q ∧
      EveryMotion A₀ l τ h ha D K R D₀ δ J ρ t m Λ D₁ E q κ ∧
      Runs l τ h ha D K R D₀ δ J ρ t


theorem from_spectrum (hl : 2 ≤ l.val) (c : CommonSpectrum l τ) : CommonMotion l τ := by
  obtain ⟨A₀⟩ := Frame.exists_chart
  obtain ⟨α,D,J,δ,m,Λ,D₁,E,q,p,a,b,u,x,v⟩ := c
  refine ⟨A₀,α,D,J,δ,m,Λ,D₁,E,q,p,a,b,u,x,?_⟩
  intro r h w
  obtain ⟨o,k,R,D₀,σ,b₀,c,d,g,j,f,t⟩ := v r h w
  obtain ⟨κ,po,s⟩ := budgets h A₀ l D D₀ R E J Λ q
  refine ⟨o,k,R,D₀,σ,b₀,κ,po,c,d,g,j,f,?_⟩
  intro a ha lt v hv l₀ y
  obtain ⟨K,H,hk,ph,hi⟩ := t a ha lt v hv l₀ y
  refine ⟨K,H,hk,ph,?_⟩
  filter_upwards [hi,s] with ρ z su
  obtain ⟨z₁,z₂,ch,k₁⟩ := z
  refine ⟨z₁,z₂,ch,?_⟩
  intro b hb le
  obtain ⟨q₁,q₂,q₃,q₄,q₅,q₆,q₇⟩ := k₁ b hb le
  exact ⟨q₁,q₂,q₃,q₄,q₅,q₆,realized_motion h ha A₀ hl z₁ q₂ q₃ ch su q₆,q₇⟩

theorem common_motion (hl : 2 ≤ l.val) (ht : 0 < τ)
    {μ : ℝ} (p : 0 < μ) (k : Strict l c) (s : Smooth l τ μ c)
    (cubic : Uniform l τ 3) (quartic : Uniform l τ 4) : CommonMotion l τ :=
  from_spectrum hl (common_spectrum hl ht p k s cubic quartic)
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
