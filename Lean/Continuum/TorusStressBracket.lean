import TorusStressHeatLine
import Mathlib.Analysis.Convex.Deriv
/-! Long secants determine a local derivative without requiring any speed of convergence of the profiles. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}


lemma from_secants (p : 0 < t) (d : HasDerivAt f z t) {h : ι → ℝ}
    (left : ∀ u, 0 < u → u < t → ∃ s : ι → ℝ, Tendsto s l (𝓝 ((f t - f u) / (t-u))) ∧
      ∀ᶠ i in l, s i ≤ h i)
    (right : ∀ u, t < u → ∃ s : ι → ℝ, Tendsto s l (𝓝 ((f u - f t) / (u-t))) ∧
      ∀ᶠ i in l, h i ≤ s i) : Tendsto h l (𝓝 z) := by
  obtain ⟨a,b⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp d
  apply tendsto_order.2
  constructor
  · intro r hr
    obtain ⟨u,e,g,m⟩ := ((a.eventually (lt_mem_nhds hr)).and
      ((show ∀ᶠ u in 𝓝[<] t, 0 < u from
        (lt_mem_nhds p).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
    obtain ⟨s,v,w⟩ := left u g m
    rw [slope_comm,slope_def_field] at e
    filter_upwards [v.eventually (lt_mem_nhds e),w] with i j k
    exact lt_of_lt_of_le j k
  intro r hr
  obtain ⟨u,e,m⟩ := ((b.eventually (gt_mem_nhds hr)).and self_mem_nhdsWithin).exists
  obtain ⟨s,v,w⟩ := right u m
  rw [slope_def_field] at e
  filter_upwards [v.eventually (gt_mem_nhds e),w] with i j k
  exact lt_of_le_of_lt k j

end YMCS.Marked.Stress
end
