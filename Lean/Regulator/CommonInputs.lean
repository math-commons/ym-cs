import StageInputs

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

open Conversion
variable {a J₀ : ℝ} (ha : 0 < a)

namespace Inputs
variable {K₁ : ℝ}

/-- The common disk for all depths now needs only the two tests on
the fixed-dilation Wilson histories. Neither test mentions the auxiliary
series, the stationary force, the solution pair or the outgoing tail. -/
theorem common_inputs (l : ℕ+) (hl : 2 ≤ l.val) {τ : ℝ} (ht : 0 < τ) :
    ∃ α D J b₀, 0 < α ∧ 0 ≤ D ∧ 0 ≤ J ∧ 0 < b₀ ∧ b₀ ≤ 1 ∧
    ∀ r, ∀ h : 0 < r, r ≤ α →
    (∃ E, Roots l τ r E ∧ D = E*E) ∧ Inverses l τ r D ∧
    ∃ J₁, 0 ≤ J₁ ∧ (∀ b, 0 < b → b ≤ b₀ → TrialInput.Supplied l τ h.le J₁ b) ∧
    ∀ η δ K₁, 0 < η → η ≤ 1 → 0 < δ → δ ≤ 1/4 → loss l r δ ≤ 1/4 → 0 ≤ K₁ →
    let R := price l r K₁ J₁
    let D₀ := multiplier l r η D
    ∃ σ, 0 < σ ∧
    ∀ a, ∀ ha : 0 < a, a ≤ r →
    ∀ c, 0 ≤ c → ∀ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) →
    ∃ (K : ℝ) (H : ℕ), 0 < K ∧ 0 < H ∧
      ∀ᶠ ρ in 𝓝[>] (0:ℝ), Fits R D₀ δ σ ρ ∧ EveryWindow l a R J δ ρ c (d H) H ∧
      ∀ b, 0 < b → b ≤ b₀ →
      let t := (ρ*σ)*b
      0 < t ∧ t ≤ ρ ∧ Disk t J ∧ ResponseAt l τ h D K R D₀ δ ρ t ∧
      TransitionAt l τ h ha D K R D₀ δ J ρ t ∧
      (Jets l τ h.le K₁ b → Turns l τ h.le η δ b → Runs l τ h ha D K R D₀ δ J ρ t) := by
  obtain ⟨α,D,J,p,q,u,f⟩ := common_response l hl ht
  obtain ⟨γ,b₀,i₁,i₂,z⟩ := TrialInput.uniform_mismatch l ht
  refine ⟨min α γ,D,J,min b₀ 1,by positivity,q,u,by positivity,min_le_right _ _,?_⟩
  intro r h m
  obtain ⟨r₁,r₂,v⟩ := f r h (le_min_iff.mp m).1
  obtain ⟨J₁,j₁,j₂⟩ := z r h.le (le_min_iff.mp m).2
  refine ⟨r₁,r₂,J₁,j₁,fun _ e y => j₂ _ e (le_min_iff.mp y).1,?_⟩
  intro η δ K₁ a₁ a₂ a₃ a₄ a₅ a₆ R D₀
  obtain ⟨σ,p₁,n⟩ := Assembly.sizes R D₀ a₃
  refine ⟨σ,p₁,?_⟩
  intro a ha w c g d j
  obtain ⟨K,H,h₁,h₂,r₃⟩ := v R D₀ δ (le_max_left _ _) (le_max_left _ _) a₃ a₄ a ha w c g d j
  refine ⟨K,H,h₁,h₂,?_⟩
  filter_upwards [r₃,n] with ρ r₄ k
  refine ⟨k,r₄.1,?_⟩
  intro b hb l₁
  obtain ⟨e₁,e₂⟩ := le_min_iff.mp l₁
  have x₁ := k.2.2.2.1
  have m₁ : σ ≤ 1 := by linarith [k.2.1]
  have y : 0 < ρ*σ*b := by positivity
  have y₁ : ρ*σ*b ≤ ρ := (mul_le_of_le_one_right (mul_pos x₁ p₁).le e₂).trans
    (mul_le_of_le_one_right x₁.le m₁)
  obtain ⟨disk,o,s,t⟩ := r₄.2 _ y y₁
  refine ⟨y,y₁,disk,o,s,?_⟩
  intro pri turn
  exact run h ha hb k r₂ o s (fun M _ p => t (.first M p))
    (combine_stages h ht hl hb a₁ a₂ a₃ (by linarith) a₅ a₆ (j₂ b hb e₁) pri turn)

end Inputs
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
