import CloverShellChargeUniform
import CloverShellFailRateWindow
import UniformVolume
/-! Apply the absolute-mass estimate only to the replicated, filled board. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.Unpaired
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Torus.Vacuum.Slice.Continuation.Combined.Axial
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q : ι → Mesh 1}


lemma terminal_mass (g : 0 ≤ β) (k : ℤ) (N : Shape) (f : Probe) :
    readout β k N f ≤ (Laws.start N β k).mass / (Z N β k).re := by
  rw [readout,expectation,norm_div]
  have p := (strict_trace N g k).2
  refine (div_le_div_of_nonneg_left (norm_nonneg _) p (Complex.re_le_norm _)).trans
    (div_le_div_of_nonneg_right ((norm_integral_le_integral_norm _).trans ?_) p.le)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (f.pos _)]
  exact integral_mono ((query N f).weight (density_integrable β k).norm)
    (density_integrable β k).norm (fun U => mul_le_of_le_one_right (norm_nonneg _) (f.hi _))

open MarkFlow

theorem mesh_variation (k : ℤ) (w : L ∈ sizes) (x : Tendsto Q G (approach thermalNode L)) :
    ∃ A R : ℝ, ∀ᶠ j in G,
      (Laws.start (Q j).sides (beta 1 (Q j).a) k).mass / (Z (Q j).sides (beta 1 (Q j).a) k).re ≤
      Real.exp (A + R * (Forest.count (Q j).sides / (beta 1 (Q j).a)^3) * beta 1 (Q j).a) := by
  obtain ⟨δ,p,y⟩ := floor_limit w x
  obtain ⟨R,v⟩ := Descent.uniform_bare_mass k
  have b : boxRatio L < |boxRatio L|+1 := by linarith [le_abs_self (boxRatio L)]
  obtain ⟨A,r⟩ := v δ (|boxRatio L|+1) p (by positivity)
  have a : Tendsto (fun j => (Q j).a) G (𝓝 0) := (tendsto_comap_iff.mp x).fst_nhds
  refine ⟨A,R,?_⟩
  filter_upwards [y,(ratio_limit x).eventually (gt_mem_nhds b),
    (large_beta a).eventually r] with j i z u
  exact u _ ⟨i,(div_le_iff₀ (pow_pos (beta_pos (Q j)) _)).mp z.le⟩

theorem mesh_mass (k : ℤ) (w : L ∈ sizes) (x : Tendsto Q G (approach thermalNode L)) :
    ∃ A R : ℝ, ∀ᶠ j in G, ∀ f : Probe, readout (beta 1 (Q j).a) k (Q j).sides f ≤
      Real.exp (A + R * (Forest.count (Q j).sides / (beta 1 (Q j).a)^3) * beta 1 (Q j).a) := by
  obtain ⟨A,R,v⟩ := mesh_variation k w x
  refine ⟨A,R,?_⟩
  filter_upwards [v] with j u f
  exact (terminal_mass (beta_pos (Q j)).le k _ f).trans u

end YMCS.Marked.Shell.Unpaired
end
