import GibbsWindow
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs

open Function
variable {I E : Type} [Fintype I] [DecidableEq I] [MeasurableSpace E]

/-- Replace just one coordinate by an independent sample, allowing
a different law for the replacement. This also handles a single site. -/
theorem replace (μ : I → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (i : I) (ρ : I → Measure E) [∀ j, IsProbabilityMeasure (ρ j)]
    (hi : ρ i = ν) (hj : ∀ j, j ≠ i → ρ j = μ j) :
    MeasurePreserving (fun p : (I → E) × E => update p.1 i p.2)
      ((Measure.pi μ).prod ν) (Measure.pi ρ) := by
  refine ⟨measurable_update', (Measure.pi_eq ?_).symm⟩
  intro s hs
  let t : I → Set E := update s i Set.univ
  have he : (fun p : (I → E) × E => update p.1 i p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi t) ×ˢ s i := by
    ext ⟨x,z⟩
    simp only [Set.mem_preimage,Set.mem_prod,Set.mem_pi,Set.mem_univ,forall_const]
    constructor
    · intro h
      refine ⟨fun j => ?_,by simpa using h i⟩
      by_cases e : j = i
      · simp [e,t]
      simpa [t,e] using h j
    · rintro ⟨p,q⟩ j
      by_cases e : j = i
      · subst j; simpa using q
      simpa [t,e] using p j
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs),he,
    Measure.prod_prod,Measure.pi_pi]
  rw [← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul univ (fun j => ρ j (s j)) (mem_univ i)]
  have e : ∏ j ∈ univ.erase i, μ j (t j) = ∏ j ∈ univ.erase i, ρ j (s j) := by
    refine prod_congr rfl fun j h => ?_
    have n := (mem_erase.mp h).1
    rw [hj j n,show t j = s j from update_of_ne n _ _]
  rw [e,hi]
  simp [t]

theorem resample (μ : I → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (i : I) (ρ : I → Measure E) [∀ j, IsProbabilityMeasure (ρ j)]
    (hi : ρ i = ν) (hj : ∀ j, j ≠ i → ρ j = μ j)
    {h : (I → E) → ℝ} (it : Integrable h (Measure.pi ρ)) :
    (∫ x, h x ∂Measure.pi ρ) =
      ∫ x, ∫ z, h (update x i z) ∂ν ∂Measure.pi μ := by
  have p := replace μ ν i ρ hi hj
  rw [← p.map_eq] at it ⊢
  rw [integral_map p.measurable.aemeasurable it.aestronglyMeasurable]
  exact integral_prod _ (it.comp_measurable p.measurable)

end YMCS.Gibbs
end
