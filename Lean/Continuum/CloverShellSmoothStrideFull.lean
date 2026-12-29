import CloverShellSmoothStrideGrid
/-! Exact fixed-torus criterion with unrestricted spacing and reference, and any fixed affine progression of target side counts. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
theorem stride_iff (l m : ℕ) (b : Axis → ℕ) (u : 0 < m) : FirstEstimate l ↔
    ∀ L ∈ sizes, ∃ z : ℝ, Tendsto (firstReal l) (residueFilter m b L) (𝓝 z) := by
  constructor
  · intro h L a
    obtain ⟨z,t⟩ := h L a
    exact ⟨z,t.mono_left inf_le_left⟩
  intro h L a
  obtain ⟨z,t⟩ := h L a
  exact ⟨z,full_of_counts a (residue_of_grid b u t)⟩

theorem fixed_stride (k : ℤ) (m : ℕ) (b : Axis → ℕ) (u : 0 < m) (hg : 0 < g) (hR : 0 < R) :
    FixedTorusLimit g k R ↔
      (∀ L ∈ sizes, ∃ z : ℝ, Tendsto (firstReal k.natAbs) (residueFilter m b L) (𝓝 z)) ∧
      (∀ r : ℕ, 2 ≤ r → ∀ p : Fin r → Label, Settles (reducedWord k.natAbs p)) := by
  rw [reduced_abs k hg hR,stride_iff _ m b u,levels_iff]
end Unpaired

end YMCS.Marked.Shell
end
