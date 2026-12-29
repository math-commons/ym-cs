import CloverShellOpPhysical
/-! Uniform bounds for the original signed centered products on every packing admitted by the fixed-period meshes. -/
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

theorem packed_products (k : ℤ) (l : L ∈ sizes) (a : 0 < δ) (w : 0 < n) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ r : Mesh 1 in approach thermalNode L, ∀ q : Observation 1 n, q.grid = r →
      Pack (blocks δ q.grid) q.node → ∀ p : Fin n → Label,
        q.grid.a^(3*n) * ‖localRead k p q‖ ≤ D ∧
        ‖localRead k p q - reducedWord k p q‖ ≤ D*q.grid.a := by
  obtain ⟨B,_,t⟩ := grid_hot k l a
  obtain ⟨C,u⟩ := band_cap k l
  refine ⟨_,fullPrice_pos B (amplitude_pos C).le n,?_⟩
  filter_upwards [t,u] with r y z q e h p
  subst r
  exact ⟨scaled_size q p (blocks_pos δ _) w h y z,scaled_error q p (blocks_pos δ _) w h y z⟩

theorem cut_word_limit (k : ℤ) {X : Samples n} (l : X ∈ separated n) (w : 0 < n)
    (a : 0 < δ) {G : Filter (Observation 1 n)} (z : G ≤ approach fieldNode X)
    (v : ∀ᶠ q in G, Pack (blocks δ q.grid) q.node) (p : Fin n → Label) :
    Tendsto (fun q => localRead k p q - reducedWord k p q) G (𝓝 0) := by
  obtain ⟨D,_,t⟩ := packed_products k l.1 a w
  have j := (grid_tends X).mono_left z
  have u := ((spacing _).comp j).const_mul D
  rw [mul_zero] at u
  refine squeeze_zero_norm' ?_ u
  filter_upwards [j.eventually t,v] with q b e
  exact (b q rfl e p).2

end Unpaired

end YMCS.Marked.Shell
end
