import CloverShellCoarseOneGrid
/-! A common sparse lattice with one cube and one grid of observation counts suffices for the full fixed-torus target. -/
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

theorem block_first_iff (l : ℕ) {θ : ℝ} (a : 0 ≤ θ) (b : θ < 1) :
    FirstEstimate l ↔ BlockFirst θ l := by
  constructor
  · intro v L g
    obtain ⟨x,t⟩ := v L g
    obtain ⟨y,u⟩ := v (fun _ => 1) (fun _ => one_pos)
    exact ⟨x-y,(t.sub (u.comp (round_limit a b L))).mono_left inf_le_left⟩
  intro v
  obtain ⟨h,y⟩ := any_power a b 3
  exact (sparse_iff l (j:=h) (fun L _ => y L)).mpr (block_to_sparse v)

theorem fixed_one_grid (k : ℤ) {θ : ℝ} (a : 0 ≤ θ) (b : θ < 1) (hg : 0 < g) (hR : 0 < R) :
    FixedTorusLimit g k R ↔ BlockFirst θ k.natAbs ∧ Restricted θ k.natAbs univ := by
  rw [reduced_abs k hg hR,block_first_iff _ a b,sparse_all _ a b]

theorem fixed_one_grid_cut (k : ℤ) {θ : ℝ} (a : 0 ≤ θ) (b : θ < 1) (hg : 0 < g) (hR : 0 < R) :
    FixedTorusLimit g k R ↔
      (∀ L ∈ sizes, ∃ z : ℝ, Tendsto
        (fun q => reducedFirst k.natAbs q - reducedFirst k.natAbs (roundCube θ q))
        (blockNode θ L) (𝓝 z)) ∧ SparseWords θ k.natAbs := by
  rw [fixed_one_grid k a b hg hR,sparse_words]
  apply and_congr_left
  intro _
  have e (L : Period) (g : L ∈ sizes) :
      Tendsto (fun q => onBlocks θ k.natAbs q -
        (reducedFirst k.natAbs q - reducedFirst k.natAbs (roundCube θ q))) (blockNode θ L) (𝓝 0) := by
    have t := (cut_limit k.natAbs g).sub
      ((cut_limit k.natAbs (show (fun _ => 1) ∈ sizes from fun _ => one_pos)).comp (round_limit a b L))
    rw [sub_zero] at t
    refine (t.mono_left (show blockNode θ L ≤ _ from inf_le_left)).congr fun q => ?_
    simp only [onBlocks,Function.comp_apply]
    ring
  constructor
  · intro h L v
    obtain ⟨z,w⟩ := h L v
    have t := w.sub (e L v)
    simp only [sub_sub_cancel,sub_zero] at t
    exact ⟨z,t⟩
  intro h L v
  obtain ⟨z,w⟩ := h L v
  have t := (e L v).add w
  simp only [sub_add_cancel,zero_add] at t
  exact ⟨z,t⟩
end Unpaired

end YMCS.Marked.Shell
end
