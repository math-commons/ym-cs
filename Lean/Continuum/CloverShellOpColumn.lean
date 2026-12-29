import CloverShellOpRecenter
/-! Unconditional signed estimates for time columns of arbitrary order, with moving positions, translations and original torus centering. -/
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

def column (i : ℕ) (x : Fin n → Site N) :=
  8+2*i ≤ (N 0).val ∧ 8+2*i ≤ (N 1).val ∧
    ∃ (v : Site N) (z : Fin n → ℕ), Apart z ∧ (∀ j, z j+8+2*i < (N 2).val) ∧
      ∀ j, x j = v + Pi.single 2 (z j : ZMod (N 2).val)

lemma column_pack (w : 0 < n) {x : Fin n → Site N} (c : column i x) : shiftedPack i x := by
  obtain ⟨a,b,v,z,t,l,u⟩ := c
  refine ⟨pivot N - v,?_⟩
  have e : (fun j => x j + (pivot N-v)) = (fun j => along N (z j)) := by
    funext j
    rw [u,along]
    abel
  rw [e]
  exact pack_along w t a b l

theorem column_estimates (k : ℤ) (l : L ∈ sizes) (a : 0 < δ) (w : 0 < n) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ r : Mesh 1 in approach thermalNode L, ∀ q : Observation 1 n, q.grid = r →
      column (blocks δ q.grid) q.node → ∀ p : Fin n → Label,
        q.grid.a^(3*n) * ‖localRead k p q‖ ≤ D ∧
        ‖localRead k p q - reducedWord k p q‖ ≤ D*q.grid.a := by
  obtain ⟨B,_,t⟩ := grid_hot k l a
  obtain ⟨C,u⟩ := band_cap k l
  refine ⟨_,fullPrice_pos B (amplitude_pos C).le n,?_⟩
  filter_upwards [t,u] with r y z q e h p
  subst r
  exact recentered q p (blocks_pos δ _) w (column_pack w h) y z

end Unpaired

end YMCS.Marked.Shell
end
