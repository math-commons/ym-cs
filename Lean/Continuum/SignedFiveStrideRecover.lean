import SignedFiveStrideLift
/-! Interpolation across a whole cell with a stronger stride on the output. -/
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

lemma BetaBound.narrow {G₂ : Filter ι} {P : ι → ℝ → ℂ}
    (a : BetaBound G₁ Q n P) (e : G₂ ≤ G₁) : BetaBound G₂ Q n P := by
  obtain ⟨V,K,u,y⟩ := a
  exact ⟨V,K,u,y.filter_mono e⟩

theorem diag_stride_recover (a : 0 ≤ θ) (v : θ < φ) (l : L ∈ sizes)
    (y : Tendsto (fun q => (firstReal k q : ℂ)) (sampledAt (aligned o θ L) id) (𝓝 z)) :
    Tendsto (fun q => (firstReal k q : ℂ)) (aligned o φ L) (𝓝 z) := by
  have w : aligned o φ L ≤ approach (thermalNode (R:=1)) L := inf_le_left
  have g := sample_block_diag a v (y.congr (first_real k))
  have t := ((diag_bound k l).narrow w).recover (tendsto_id.mono_left w) g
  exact t.congr fun q => ((first_real k q).trans (diag_read k q)).symm

theorem word_stride_recover (a : 0 ≤ θ) (v : θ < φ) {p : Fin n → Label} (l : X.1 ∈ sizes)
    (y : Tendsto (localRead k p)
      (sampledAt (strideNode (blockPower o.val θ) univ X) Observation.grid) (𝓝 z)) :
    Tendsto (localRead k p) (strideNode (blockPower o.val φ) univ X) (𝓝 z) := by
  have w := stride_le (blockPower o.val φ) univ X
  have g := sample_block_word (o:=o) a v y
  have t := ((word_bound k p l).narrow w).recover ((grid_tends X).mono_left w) g
  exact t.congr fun x => (curve_read k p x).symm

end YMCS.Marked.Shell.LocalPhase
end
