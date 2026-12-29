import CellCompress
import CellStrict
set_option autoImplicit false
namespace YMCS.Torus
open Filter Bridge.Plane MeasureTheory
open scoped Topology ComplexOrder
noncomputable section

lemma gauge_partition (N : Shape) (β : ℝ) :
    (Z N β 0).re = ∫ U, gauge β U ∂prior N := by
  simp [Z,density,determinant,integral_complex_ofReal]

/-- Lower comparison for the actual signed Wilson integral. The
normalization is Haar probability per link, with no level-dependent
vacuum factor. -/
theorem pure_lower (N : Shape) {β : ℝ} (p : 0 ≤ β) (k : ℤ) :
    (∫ U, gauge β U ∂prior N) ≤ (Z N β k).re := by
  have u := Complex.continuous_re.continuousAt.tendsto.comp (charge_limit p 0 N)
  have v := Complex.continuous_re.continuousAt.tendsto.comp (charge_limit p k.natAbs N)
  have e := le_of_tendsto_of_tendsto' u v (fun j => compare_traces β p j k.natAbs N)
  rw [← gauge_partition,charge_sign N β k]
  split <;> exact e

theorem wilson_dominates (N : Shape) {β : ℝ} (p : 0 ≤ β) (k : ℤ) :
    0 < Z N β 0 ∧ Z N β 0 ≤ Z N β k := by
  obtain ⟨a,b⟩ := strict_trace N p 0
  have h := pure_lower N p k
  rw [← gauge_partition] at h
  have v := (strict_trace N p k).1
  rw [a,v,Complex.real_le_real,Complex.zero_lt_real]
  exact ⟨b,h⟩
end
end YMCS.Torus
