import SignedFiveStrideCell
/-! Keep both restrictions on sampled meshes while recovering arbitrary inverse couplings. -/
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

lemma sample_block_diag (a : 0 ≤ θ) (v : θ < φ)
    (y : Tendsto (oneDiag k 0) (sampledAt (aligned o θ L) id) (𝓝 z)) :
    SampleLimit (aligned o φ L) id (diagCurve k) z := by
  intro ε u
  have h₀ := sampled_bound y u
  rw [aligned,eventually_inf_principal] at h₀ ⊢
  filter_upwards [all_mesh h₀,cell_stride a v L o.val] with q e f₀ g b d m₀
  have t : Divisible o θ (regrid q b d) := fun i => dvd_trans (f₀ b d) (g i)
  have r₀ := e b d t (re_sampled d m₀)
  rw [diag_read,re_beta] at r₀
  exact r₀

lemma sample_block_word (a : 0 ≤ θ) (v : θ < φ) {p : Fin n → Label}
    (y : Tendsto (localRead k p)
      (sampledAt (strideNode (blockPower o.val θ) univ X) Observation.grid) (𝓝 z)) :
    SampleLimit (strideNode (blockPower o.val φ) univ X) Observation.grid (wordCurve k p) z := by
  intro ε u
  have h₀ := sampled_bound y u
  rw [strideNode,eventually_inf_principal] at h₀ ⊢
  filter_upwards [all_obs h₀,(grid_tends X).eventually (cell_stride a v X.1 o.val)]
    with x e f₀ g b d m₀
  have t : ∀ i ∈ (univ : Finset Axis), bySpacing (blockPower o.val θ) (regrid x.grid b d) ∣
      (x.grid.sides i).val := fun i r₀ => dvd_trans (f₀ b d) (g i r₀)
  have l := e b d t (re_sampled d m₀)
  rw [curve_read,show (replaceGrid x b d).grid = regrid x.grid b d from rfl,re_beta] at l
  exact l

end YMCS.Marked.Shell.LocalPhase
end
