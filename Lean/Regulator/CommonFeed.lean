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

open Conversion Smoothing.MatrixData Criterion VacuumDensity Inputs

def TuningAt (s : Scale l m Λ) (C₀ : ℝ) :=
  ∃ d ε : ℝ, 0 < d ∧ 0 < ε ∧
    ∀ {b δ : ℝ}, 0 < b → b ≤ ε → b ≤ δ → δ ≤ d →
      ∃ P, TwoFields.Coarse.Ready s C₀ P ∧ P.t = b ∧ P.δ = δ ∧ P.u = d

/-- The auxiliary pair m₁,H₁ only parametrizes the deletion scale.
The spectral interval for the actual Hessian is set by m, Λ and q. -/
def CommonFeed (l : ℕ+) (τ : ℝ) :=
  ∃ (A₀ : Frame.Chart), ∃ α D J δ m Λ D₁ E q, 0 < α ∧ 0 ≤ D ∧ 0 ≤ J ∧ 0 < δ ∧ δ ≤ 1/4 ∧
  ∀ r, ∀ h : 0 < r, r ≤ α →
    (∃ E, Roots l τ r E ∧ D = E*E) ∧ Inverses l τ r D ∧
    ∃ R D₀ σ b₀ κ, 0 < κ ∧ 1 ≤ R ∧ 0 ≤ D₀ ∧ 0 < σ ∧ 0 < b₀ ∧ b₀ ≤ 1 ∧
    ∀ m₁ H₁, 0 < m₁ → 0 < H₁ →
    ∃ s₁ : Scale l m₁ H₁, s₁.r ≤ r*(1/l.val) ∧
    ∀ c, 0 ≤ c → ∀ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) →
    ∃ (K : ℝ) (H : ℕ), 0 < K ∧ 0 < H ∧
      ∀ᶠ ρ in 𝓝[>] (0:ℝ), Fits R D₀ δ σ ρ ∧ EveryWindow l s₁.r R J δ ρ c (d H) H ∧
      Chosen l τ h D K R D₀ ρ m Λ D₁ E q ∧
      ∀ b, 0 < b → b ≤ b₀ →
      let t := (ρ*σ)*b
      0 < t ∧ t ≤ ρ ∧ Disk t J ∧
      Runs l τ h s₁.disk.data.pos D K R D₀ δ J ρ t ∧
      ∃ s₂ : Scale l m₁ H₁, s₂.r = s₁.r ∧ 0 < scaleHigh s₂ ∧ scaleHigh s₂ ≤ κ*t ∧
        UniformFeed s₁ s₂ A₀ τ h D K R D₀ δ J ρ t m Λ D₁ E q ∧
        ∀ k : ℤ, ∀ C : ℝ, TuningAt s₂ (fixedCost s₁ k R K+C)

theorem from_motion (a : CommonMotion l τ) : CommonFeed l τ := by
  obtain ⟨A₀,α,D,J,δ,m,Λ,D₁,E,q,p,a,b,u,x,v⟩ := a
  refine ⟨A₀,α,D,J,δ,m,Λ,D₁,E,q,p,a,b,u,x,?_⟩
  intro r h w
  obtain ⟨o,k,R,D₀,σ,b₀,κ,po,c,d,g,j,f,t⟩ := v r h w
  refine ⟨o,k,R,D₀,σ,b₀,κ,po,c,d,g,j,f,?_⟩
  intro m₁ H₁ p y
  obtain ⟨s₁,⟨A₁⟩⟩ := setup l h p y
  have m₀ : s₁.r ≤ r := A₁.same.trans (mul_le_of_le_one_right h.le
    (one_div_le_one_div_of_le one_pos (by exact_mod_cast l.property) |>.trans (by norm_num)))
  refine ⟨s₁,A₁.same,?_⟩
  intro v hv l₀ y₀
  obtain ⟨K,H,hk,ph,hi⟩ := t s₁.r s₁.disk.data.pos m₀ v hv l₀ y₀
  refine ⟨K,H,hk,ph,?_⟩
  filter_upwards [hi,make_room A₁ D R E Λ q κ] with ρ z su
  obtain ⟨z₁,z₂,ch,k₁⟩ := z
  refine ⟨z₁,z₂,ch,?_⟩
  intro b hb le
  obtain ⟨q₁,q₂,q₃,_,_,_,q₆,q₇⟩ := k₁ b hb le
  obtain ⟨s₂,eq,k,w⟩ := retune s₁ (mul_pos po q₁)
  have rm := su _ q₁ q₂ _ k.le w
  exact ⟨q₁,q₂,q₃,q₇,s₂,eq,k,w,uniform_feed h s₁ s₂ A₀ A₁ eq rm w z₁ q₂ q₆,
    fun _ _ => TwoFields.Coarse.prepare s₂ _⟩

theorem common_feed (hl : 2 ≤ l.val) (ht : 0 < τ)
    {μ : ℝ} (p : 0 < μ) (k : Strict l c) (s : Smooth l τ μ c)
    (cubic : Uniform l τ 3) (quartic : Uniform l τ 4) : CommonFeed l τ :=
  from_motion (common_motion hl ht p k s cubic quartic)
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
