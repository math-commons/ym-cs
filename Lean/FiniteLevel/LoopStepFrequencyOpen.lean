import LoopStepFrequencyCount
import Mathlib.MeasureTheory.Measure.Portmanteau
/-!
# Positive interval mass survives a weak limit of finite spectral measures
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

namespace Frequency
open scoped ENNReal

/-- A useful finite-measure form of the open-set consequence of weak
convergence. No normalization by the mode mass is required. -/
theorem persistence {μ : ℕ → FiniteMeasure ℝ} {ν : FiniteMeasure ℝ}
    (t : Tendsto μ atTop (𝓝 ν)) {S : Set ℝ} (o : IsOpen S)
    (p : 0 < (ν : Measure ℝ) S) :
    ∀ᶠ n : ℕ in atTop, 0 < (μ n : Measure ℝ) S := by
  have z := p.trans_le (measure_mono (Set.subset_univ S))
  have s : (ν : Measure ℝ) Sᶜ < (ν : Measure ℝ) Set.univ := by
    rw [measure_compl o.measurableSet (measure_ne_top _ _)]
    exact ENNReal.sub_lt_self (measure_ne_top _ _) z.ne' p.ne'
  obtain ⟨r,sr,ru⟩ := exists_between s
  have w : Tendsto (fun n => (μ n : Measure ℝ) Set.univ) atTop
      (𝓝 ((ν : Measure ℝ) Set.univ)) := by
    simp only [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact (ENNReal.tendsto_coe.mpr (FiniteMeasure.continuous_mass.continuousAt.tendsto.comp t))
  filter_upwards [eventually_lt_of_limsup_lt
    ((FiniteMeasure.limsup_measure_closed_le_of_tendsto t o.isClosed_compl).trans_lt sr),
    w.eventually (lt_mem_nhds ru)] with n r₁ r₂
  by_contra! h
  rw [measure_compl o.measurableSet (measure_ne_top _ _),nonpos_iff_eq_zero.mp h,
    tsub_zero] at r₁
  exact (not_lt.mpr r₁.le) r₂

end Frequency

end Step

#print axioms Step.Frequency.persistence

end YMCS.Torus.WilsonLoop.Time
