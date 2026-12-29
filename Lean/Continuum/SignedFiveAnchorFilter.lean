import SignedFiveShiftLimit
/-! The same integer geometry at reciprocal spacing satisfies an arbitrarily slightly weaker stride. -/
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

theorem anchor_aligned (o : ℕ+) (L : Period) (a : 0 ≤ θ) (v : θ < φ) :
    Tendsto hubGrid (aligned o φ L) (netFilter ExactCount (aligned o θ L) id) := by
  have t : aligned o φ L ≤ approach (thermalNode (R:=1)) L := inf_le_left
  refine tendsto_inf.mpr ⟨tendsto_inf.mpr
    ⟨(hub_limit L).mono_left t,tendsto_principal.mpr ?_⟩,
    tendsto_principal.mpr (.of_forall hub_exact)⟩
  rw [aligned,eventually_inf_principal]
  filter_upwards [cell_stride a v L o.val] with q e h₀ i
  exact dvd_trans (e _ (hub_in q)) (h₀ i)

theorem anchor_stride (o : ℕ+) (X : Samples n) (a : 0 ≤ θ) (v : θ < φ) :
    Tendsto hubObs (strideNode (blockPower o.val φ) univ X)
      (netFilter ExactCount (strideNode (blockPower o.val θ) univ X) Observation.grid) := by
  refine tendsto_inf.mpr ⟨tendsto_inf.mpr
    ⟨(hub_observation X).mono_left (stride_le _ _ _),tendsto_principal.mpr ?_⟩,
    tendsto_principal.mpr (.of_forall fun x => hub_exact x.grid)⟩
  rw [strideNode,eventually_inf_principal]
  filter_upwards [(grid_tends X).eventually (cell_stride a v X.1 o.val)] with x e h₀ i w₀
  exact dvd_trans (e _ (hub_in x.grid)) (h₀ i w₀)

end YMCS.Marked.Shell.LocalPhase
end
