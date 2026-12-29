import CircuitTime

/-!
# Common transverse sampling for a finite set of local time translations
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal ComplexConjugate
namespace YMCS.Marked.Corner.Circuit
open Torus Torus.ShortTrace Torus.ObservationGrid
open Torus.Bridge Chart
open Five.Exterior.Slab.AlongTime
open Five.Exterior.Counts
open Five.Exterior.Counts.Crossover (Scale count)
open InfiniteBox.Discrete (number)
open Clover (Domain bulkWeight)
open Freeze (With Supported)
open Stress (bareList bare_valid unitWeight)
variable {l d p k n m : ℕ} {σ B : ℝ}
variable {ι : Type} {φ : Filter ι} {V : Ultrafilter ι} {G : ι → Mesh 1}
variable {L U T X Y J K R S D M : ι → ℕ}
variable {F₀ G₀ : ι → Chart.Input → ℂ}

variable {I : Type} [Fintype I] {f : I → ι → ℕ → ℂ} {w : ℂ}

lemma Spatial.sum (b : ∀ j, Spatial φ G (f j) w) :
    Spatial φ G (fun i k => ↑(∑ j, dist (f j i k) w : ℝ)) 0 := by
  choose u t h using b
  refine ⟨fun n => ↑(∑ j, dist (u j n) w : ℝ),?_,fun m v M a => ?_⟩
  · have d := tendsto_finsetSum univ (fun j _ => (t j).dist (tendsto_const_nhds (x:=w)))
    simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp d)
  · exact Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_finsetSum univ
      (fun j _ => (h j m v M a).dist (tendsto_const_nhds (x:=w))))

theorem Spatial.together (b : ∀ j, Spatial φ G (f j) w)
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) (a : lengthens φ G L) (k : ℕ) :
    ∃ M, lengthens φ G M ∧ (∀ᶠ i in φ, (2*k)*M i ≤ L i) ∧
      ∀ j, 0 < j → j ≤ k → ∀ t, Tendsto (fun i => f t i (j*M i)) φ (𝓝 w) := by
  obtain ⟨M,p,g,q⟩ := diagonal (k:=k) a ((Spatial.sum b).test v a)
  refine ⟨M,p,g,fun j u z t => ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have y := (q j u z).norm
  rw [norm_zero] at y
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) (.of_forall fun i => ?_) y
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact (single_le_sum (f:=fun s => dist (f s i (j*M i)) w)
    (fun _ _ => dist_nonneg) (mem_univ t)).trans (le_abs_self _)

#print axioms Spatial.sum
#print axioms Spatial.together

end YMCS.Marked.Corner.Circuit
