import SignedFiveSampleControl
/-! Interpolation from a fixed polynomial spacing grid for functions with a known scaling power. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {ε w : ℝ} {X : Samples n}

variable {ι : Type} {G₁ : Filter ι} {Q : ι → Mesh 1} {u₁ : ι → ℝ}

variable {z : ℂ} {P : ι → ℝ → ℂ}

def BetaBound (G₁ : Filter ι) (Q : ι → Mesh 1) (n : ℕ) (P : ι → ℝ → ℂ) :=
  ∃ V K : ℝ, 0 ≤ V ∧ ∀ᶠ i in G₁, BJet (betaCell (Q i)) (V*scaleCount (Q i)^3)
    (n+1) (K*scaleCount (Q i)^n) (P i)

lemma BetaBound.subtract (a : BetaBound G₁ Q n P) (z : ℂ) :
    BetaBound G₁ Q n (fun i x => P i x-z) := by
  obtain ⟨V,K,v,e⟩ := a
  refine ⟨V,K+‖z‖,v,?_⟩
  filter_upwards [e] with i b
  have r₀ : 1 ≤ scaleCount (Q i) := by linarith [ref_ge (Q i)]
  have d₀ := mul_nonneg v (pow_nonneg (zero_le_one.trans r₀) 3)
  apply (b.sub (BJet.constant _ d₀ _ z)).more d₀
  rw [add_mul]
  exact add_le_add le_rfl (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ r₀))

lemma sampling_vanish (h₀ : Tendsto Q G₁ (approach thermalNode L)) (K v : ℝ) (n : ℕ) :
    Tendsto (fun i => sampleB (n+1) * (K*scaleCount (Q i)^n) *
      (v*scaleCount (Q i)^3*deltaBeta (Q i))^(n+1)) G₁ (𝓝 0) := by
  simp_rw [sampling_cost]
  exact tendsto_const_nhds.div_atTop ((ref_infty L).comp h₀)

end YMCS.Marked.Shell.LocalPhase
end
