import LoopStepNearPacket
/-!
# Successive truncations with arbitrary signed variation at a fixed stop
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Near
variable {α E : Type*} [NormedAddCommGroup E] {f : Filter α}
  {u v : α → E}

theorem stops {tail : ℕ → ℝ} {price : ℕ → ℕ → ℝ}
    (h : Tendsto tail atTop (𝓝 0))
    (b : ∀ᶠ i in atTop, Tendsto (price i) atTop (𝓝 0))
    (w : ∀ᶠ i in atTop, ∀ᶠ j in atTop, ∀ ε > (0:ℝ), ∀ᶠ x in f,
      ‖u x - v x‖ ≤ tail i + price i j + ε) :
    Tendsto (fun x => u x - v x) f (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ d
  have p : 0 < δ/4 := by positivity
  obtain ⟨i,hi,si,wi⟩ := ((h.eventually (gt_mem_nhds p)).and (b.and w)).exists
  obtain ⟨j,hj,sj⟩ := ((si.eventually (gt_mem_nhds p)).and wi).exists
  filter_upwards [sj _ p] with x e
  rw [dist_zero_right]
  change tail i < δ/4 at hi
  change price i j < δ/4 at hj
  exact e.trans_lt (by linarith)

theorem through_stops {tail : ℕ → ℝ} {price : ℕ → ℕ → ℝ}
    (h : Tendsto tail atTop (𝓝 0))
    (b : ∀ᶠ i in atTop, Tendsto (price i) atTop (𝓝 0))
    (w : ∀ᶠ i in atTop, ∀ᶠ j in atTop, ∃ r : α → ℝ,
      Tendsto r f (𝓝 0) ∧ ∀ᶠ x in f, ‖u x - v x‖ ≤ tail i + price i j + r x)
    {z : E} (a : Tendsto v f (𝓝 z)) :
    Tendsto u f (𝓝 z) := by
  have ww : Tendsto (fun x => u x - v x) f (𝓝 0) := by
    apply stops h b
    filter_upwards [w] with i hi
    filter_upwards [hi] with j hj
    obtain ⟨r,e,t⟩ := hj
    intro ε p
    filter_upwards [t,e.eventually (gt_mem_nhds p)] with x y l
    exact y.trans (add_le_add le_rfl l.le)
  simpa only [sub_add_cancel,zero_add] using ww.add a

end Near
end Step

#print axioms Step.Near.stops
#print axioms Step.Near.through_stops

end YMCS.Torus.WilsonLoop.Time
