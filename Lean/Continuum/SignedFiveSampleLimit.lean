import SignedFiveSampleRecover
/-! A uniform limit on the sampled inverse couplings implies the same limit throughout the cell. -/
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

def SampleLimit (G₁ : Filter ι) (Q : ι → Mesh 1) (P : ι → ℝ → ℂ) (z : ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in G₁, ∀ b ∈ betaCell (Q i), IndexedBeta (Q i) b → ‖P i b-z‖ ≤ ε

lemma small_tolerance (A : ℝ) (u : 0 < ε) : ∃ v : ℝ, 0 < v ∧ 2*(A*v+v) < ε := by
  have a : Tendsto (fun v : ℝ => 2*(A*v+v)) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun v : ℝ => 2*(A*v+v)) (𝓝 0) (𝓝 (2*(A*0+0))) :=
      (show Continuous (fun v : ℝ => 2*(A*v+v)) by fun_prop).continuousAt
    simpa using h₀.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have c₀ : ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v := self_mem_nhdsWithin
  exact (c₀.and (a.eventually (gt_mem_nhds u))).exists

theorem BetaBound.recover (a : BetaBound G₁ Q n P) (h₀ : Tendsto Q G₁ (approach thermalNode L))
    (e : SampleLimit G₁ Q P z) :
    Tendsto (fun i => P i (beta 1 (Q i).a)) G₁ (𝓝 z) := by
  obtain ⟨V,K,_,g⟩ := a.subtract z
  refine Metric.tendsto_nhds.mpr fun ε y => ?_
  obtain ⟨v,u,w₀⟩ := small_tolerance (sampleA (n+1)) y
  filter_upwards [g,h₀.eventually (mesh_room L (n+1)),e v u,
    (sampling_vanish h₀ K V n).eventually (gt_mem_nhds u)] with i d₀ f₀ l c₀
  rw [dist_eq_norm]
  refine (project_norm d₀ f₀ l).trans_lt ?_
  exact lt_trans (mul_lt_mul_of_pos_left (add_lt_add_right c₀ _) (by norm_num)) w₀

end YMCS.Marked.Shell.LocalPhase
end
