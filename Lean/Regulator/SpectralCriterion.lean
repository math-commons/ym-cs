import CertifiedSteps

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

/-- The spectral series, actual angular maps and classical step all use
the same t. Chosen and EveryStep hold simultaneously with all depths. -/
def CommonSpectrum (l : ℕ+) (τ : ℝ) :=
  ∃ α D J δ m Λ D₁ E q, 0 < α ∧ 0 ≤ D ∧ 0 ≤ J ∧ 0 < δ ∧ δ ≤ 1/4 ∧
  ∀ r, ∀ h : 0 < r, r ≤ α →
    (∃ E, Roots l τ r E ∧ D = E*E) ∧ Inverses l τ r D ∧
    ∃ R D₀ σ b₀, 1 ≤ R ∧ 0 ≤ D₀ ∧ 0 < σ ∧ 0 < b₀ ∧ b₀ ≤ 1 ∧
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
      Runs l τ h ha D K R D₀ δ J ρ t

theorem from_disk (hl : 2 ≤ l.val) (ht : 0 < τ)
    (z : UniformDisk l τ) : CommonSpectrum l τ := by
  obtain ⟨α,D,J,δ,b,p,g,x,y,u⟩ := z
  obtain ⟨γ,m,Λ,D₁,E,q,a,j⟩ := choose l ht
  refine ⟨min α γ,D,J,δ,m,Λ,D₁,E,q,lt_min b a,p,g,x,y,?_⟩
  intro r h w
  obtain ⟨k₁,k₂⟩ := le_min_iff.mp w
  obtain ⟨c₁,c₂,R,D₀,σ,b₀,o,d,p₁,p₂,p₃,f⟩ := u r h k₁
  refine ⟨c₁,c₂,R,D₀,σ,b₀,o,d,p₁,p₂,p₃,?_⟩
  intro s t e c n d₀ l₁
  obtain ⟨K,H,i₁,i₂,t₁⟩ := f s t e c n d₀ l₁
  refine ⟨K,H,i₁,i₂,?_⟩
  filter_upwards [t₁,j r h k₂ D K R D₀ o d] with ρ v ch
  refine ⟨v.1,v.2.1,ch,?_⟩
  intro b hb w₀
  obtain ⟨z₁,z₂,z₃,z₄,z₅,z₆⟩ := v.2.2 b hb w₀
  exact ⟨z₁,z₂,z₃,z₄,z₅,every h hl ch v.1 z₁ z₂,z₆⟩

theorem common_spectrum (hl : 2 ≤ l.val) (ht : 0 < τ)
    {μ : ℝ} (p : 0 < μ) (k : Strict l c) (s : Smooth l τ μ c)
    (cubic : Uniform l τ 3) (quartic : Uniform l τ 4) : CommonSpectrum l τ :=
  from_disk hl ht (Criterion.classical hl ht p k s cubic quartic)

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
