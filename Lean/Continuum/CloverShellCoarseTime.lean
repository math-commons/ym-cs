import CloverShellCoarseChoice
import CloverShellCoarseExact
/-! Remove the sparse time restriction for all moving separated observations, keeping the other count conditions. -/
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
variable {X : Samples n} {Q : ι → Observation 1 n} {J : ι → ℕ} {θ : ℝ} {l : ℕ} {z : ℂ}

theorem remove_time {D : Finset Axis} (l : ℕ) (a : 0 ≤ θ) (b : θ < 1)
    (x : X ∈ separated n) (n₀ : 0 < n) (p : Fin n → Label)
    (v : Tendsto (localRead l p) (sparseNode θ (insert 2 D) X) (𝓝 z)) :
    Tendsto (localRead l p) (sparseNode θ D X) (𝓝 z) := by
  let G := sparseNode θ D X
  have t : Tendsto id G (approach fieldNode X) := tendsto_id.mono_right (sparse_le _ _ _)
  obtain ⟨δ,u,y,V,W,e⟩ := choose_strips x t
  obtain ⟨_,g⟩ := any_power a b (3*n)
  have r := path_limit (v:=V) (w:=W) x.1 u l n₀ p ((grid_tends X).comp t)
    (g X.1) (e.mono fun _ o => aligned_room o n₀) (z:=z) (by
      intro j
      have s := v.comp (insert_sparse x (tendsto_id : Tendsto id G G) y (g X.1) j)
      refine s.congr' ?_
      filter_upwards [e] with q m
      exact inserted_read m _ _ _)
  refine r.congr' ?_
  filter_upwards [e] with q m
  simp only [pathSignal,zero_add]
  exact (aligned_read m _ _).symm
end Unpaired

end YMCS.Marked.Shell
end
