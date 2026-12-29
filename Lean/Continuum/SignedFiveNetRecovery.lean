import SignedFiveNetCost
/-! Transfer uniform limits on dense subsets of each cell back to every input mesh. -/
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

open MarkFlow
variable {o : ℕ+} {θ φ τ : ℝ} {z : ℂ}

variable {δ : ℝ} {P : Mesh 1 → Prop} {Y₁ : ι → ℝ → ℂ}

def NetLimit (P : Mesh 1 → Prop) (G₁ : Filter ι) (Q : ι → Mesh 1) (Y₁ : ι → ℝ → ℂ) (z : ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in G₁, ∀ b, ∀ e : b ∈ betaCell (Q i),
    P (regrid (Q i) b e) → ‖Y₁ i b-z‖ ≤ ε

theorem net_recovery (a : ∀ h, SurfaceBound G₁ Q n h Y₁) (t₀ : Tendsto Q G₁ (approach thermalNode L))
    (u : CellNet δ P) (p : 0 < δ) (e : NetLimit P G₁ Q Y₁ z) :
    Tendsto (fun i => Y₁ i (beta 1 (Q i).a)) G₁ (𝓝 z) := by
  obtain ⟨h,c₀⟩ := order_exists n p
  obtain ⟨V,K,_,g₀⟩ := (a h).subtract z
  refine Metric.tendsto_nhds.mpr fun ε y => ?_
  obtain ⟨v,u₀,w₀⟩ := small_tolerance (sampleA h) y
  filter_upwards [g₀,t₀.eventually (width_room L h p),e v u₀,
    (net_vanish t₀ K V c₀).eventually (gt_mem_nhds u₀)] with i d₀ f₀ l r₀
  rw [dist_eq_norm]
  refine (net_project u d₀ f₀ l).trans_lt ?_
  exact lt_trans (mul_lt_mul_of_pos_left (add_lt_add_right r₀ _) (by norm_num)) w₀

end YMCS.Marked.Shell.LocalPhase
end
