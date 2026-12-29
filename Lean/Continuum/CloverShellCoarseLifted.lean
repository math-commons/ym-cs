import CloverShellCoarseFraction
/-! The inserted observations converge at the original sample including every prescribed integer lift. -/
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

theorem insert_limit (x : X ∈ separated n) (t : Tendsto Q F (approach fieldNode X))
    (y : ∀ q, Site (Q q).grid.sides) (b : Tiny F (Observation.grid ∘ Q) J) :
    Tendsto (fun q => insertRows (Q q) (y q) (J q)) F (approach fieldNode X) := by
  have w := tendsto_comap_iff.mp t
  have a := tendsto_comap_iff.mp (stretch_limit ((grid_tends X).comp t) b)
  refine tendsto_comap_iff.mpr (w.fst_nhds.prodMk_nhds
    (a.snd_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun d => ?_)))
  have c := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp w.snd_nhds.snd_nhds k) d
  have u := Tendsto.div b (tendsto_pi_nhds.mp a.snd_nhds d) (x.1 d).ne'
  rw [zero_div] at u
  have z : Tendsto (fun q => (Torus.sample (insertRows (Q q) (y q) (J q))).2 k d -
      (Torus.sample (Q q)).2 k d) F (𝓝 0) := by
    exact squeeze_zero_norm (fun q => fraction_move (Q q) (y q) (J q) k d) u
  have e := z.add c
  rw [zero_add] at e
  exact e.congr fun q => sub_add_cancel _ _
end Unpaired

end YMCS.Marked.Shell
end
