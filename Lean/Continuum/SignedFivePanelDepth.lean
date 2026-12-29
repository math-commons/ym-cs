import SignedFiveFiniteCriterion
/-! Simultaneous divergence of accepted depths at all quadrature points, including every growing family of panels. -/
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

variable {G₂ : Filter ι} {H : ι → ι} {T U : ι → ℂ}

variable {R R₁ : Selection}

def countDepth (o : ℕ+) (τ : ℝ) (b : ℕ) (θ : ℝ) :=
  actualDepth o τ (measuredCap o τ (gridDepth b θ))

def deepCell (o : ℕ+) (τ θ : ℝ) (j : ℕ) (q : Mesh 1) :=
  ∀ b, ∀ e : b ∈ betaCell q, j ≤ countDepth o τ o.val θ (regrid q b e) ∧
    j ≤ countDepth 1 τ o.val θ (refGrid (regrid q b e))

theorem panel_depth (m₀ : 1 < o.val) (p : 0 < τ) (a : 0 < θ) (v₁ : θ < φ)
    (b₀ : φ < 1) (l : L ∈ sizes) (j : ℕ) :
    ∀ᶠ q in aligned o φ L, deepCell o τ θ j q := by
  obtain ⟨_,u₀,_,h₀⟩ := measured_depths p m₀ a (v₁.trans b₀) l
  have g₀ := u₀.eventually (eventually_ge_atTop j)
  rw [aligned,eventually_inf_principal] at g₀ ⊢
  filter_upwards [cell_stride a.le v₁ L o.val,all_mesh g₀,
    all_mesh (h₀.eventually (eventually_ge_atTop j))] with q y e t₀ d₀ b w
  exact ⟨e b w (fun i => dvd_trans (y _ w) (d₀ i)),t₀ b w⟩

theorem word_panel_depth (m₀ : 1 < o.val) (p : 0 < τ) (a : 0 < θ) (v₁ : θ < φ)
    (b₀ : φ < 1) (l : X.1 ∈ sizes) (j : ℕ) :
    ∀ᶠ x in strideNode (blockPower o.val φ) univ X, deepCell o τ θ j x.grid := by
  have e : Tendsto Observation.grid (strideNode (blockPower o.val φ) univ X) (aligned o φ X.1) := by
    refine tendsto_inf.mpr ⟨(grid_tends X).mono_left (stride_le _ _ _),tendsto_principal.mpr ?_⟩
    filter_upwards [on_stride (tendsto_id : Tendsto id
      (strideNode (blockPower o.val φ) univ X) _)] with x g₀ i
    exact g₀ i (mem_univ i)
  exact e.eventually (panel_depth m₀ p a v₁ b₀ l j)

end YMCS.Marked.Shell.LocalPhase
end
