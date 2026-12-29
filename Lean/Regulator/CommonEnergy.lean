import TrialRoute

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

/-- One fixed-size trial per step suffices for a common disk at every
depth. The cost of a non-linear term in the trial need only be finite
and uniformly bounded. The linear rotation still needs the small row
bound in Bounds. -/
theorem common_from_energy (l : ℕ+) (hl : 2 ≤ l.val) {τ : ℝ} (ht : 0 < τ) :
    ∃ α D J, 0 < α ∧ 0 ≤ D ∧ 0 ≤ J ∧ ∀ r, ∀ h : 0 < r, r ≤ α →
    (∃ E, Roots l τ r E ∧ D = E*E) ∧ Inverses l τ r D ∧
    ∀ R D₀ δ : ℝ, 1 ≤ R → 0 ≤ D₀ → 0 < δ → δ ≤ 1/4 →
    ∃ σ, 0 < σ ∧
    ∀ a, ∀ ha : 0 < a, a ≤ r →
    ∀ c, 0 ≤ c → ∀ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) →
    ∃ (K : ℝ) (H : ℕ), 0 < K ∧ 0 < H ∧
      ∀ᶠ ρ in 𝓝[>] (0:ℝ), Fits R D₀ δ σ ρ ∧ EveryWindow l a R J δ ρ c (d H) H ∧
      ∀ b, 0 < b → b ≤ 1 →
      let t := (ρ*σ)*b
      0 < t ∧ t ≤ ρ ∧ Disk t J ∧ ResponseAt l τ h D K R D₀ δ ρ t ∧
      TransitionAt l τ h ha D K R D₀ δ J ρ t ∧
      (Available l τ h D R D₀ δ b → Runs l τ h ha D K R D₀ δ J ρ t) := by
  obtain ⟨α,D,J,p,q,u,f⟩ := common_response l hl ht
  refine ⟨α,D,J,p,q,u,?_⟩
  intro r h m
  obtain ⟨r₁,r₂,v⟩ := f r h m
  refine ⟨r₁,r₂,?_⟩
  intro R D₀ δ i e z x
  obtain ⟨σ,p₁,n⟩ := sizes R D₀ z
  refine ⟨σ,p₁,?_⟩
  intro a ha w c g d j
  obtain ⟨K,H,h₁,h₂,r₃⟩ := v R D₀ δ i e z x a ha w c g d j
  refine ⟨K,H,h₁,h₂,?_⟩
  filter_upwards [r₃,n] with ρ r₄ k
  refine ⟨k,r₄.1,?_⟩
  intro b hb l₁
  have x₁ := k.2.2.2.1
  have m₁ : σ ≤ 1 := by linarith [k.2.1]
  have y : 0 < ρ*σ*b := by positivity
  have y₁ : ρ*σ*b ≤ ρ := (mul_le_of_le_one_right (mul_pos x₁ p₁).le l₁).trans
    (mul_le_of_le_one_right x₁.le m₁)
  obtain ⟨disk,o,s,t⟩ := r₄.2 _ y y₁
  exact ⟨y,y₁,disk,o,s,iterate h ha hb k r₂ o s (fun M _ p => t (.first M p))⟩

end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
