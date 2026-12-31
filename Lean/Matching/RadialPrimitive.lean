import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
/-!
# Radial integral for the blowup at a simple preimage
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology
namespace YMCS.Terminal.Band.Scale
variable {t : ℝ}

def weight (r : ℝ) := 1 / (1+r^2)^2
def primitive (r : ℝ) := (arctan r - r/(1+r^2))/2

lemma primitive_d (r : ℝ) :
    HasDerivAt primitive (r^2 * weight r) r := by
  have v : 0 < 1 + r^2 := by positivity
  have q := ((hasDerivAt_arctan r).sub ((hasDerivAt_id' r).div
    (((hasDerivAt_id' r).pow 2).const_add 1) v.ne')).div_const 2
  unfold primitive weight
  convert q using 1 <;> try rfl
  simp only [Pi.pow_apply]
  push_cast
  field_simp
  ring

lemma primitive_inf : Tendsto primitive atTop (𝓝 (π/4)) := by
  have a := tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop
  have u : Tendsto (fun r : ℝ => r/(1+r^2)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds tendsto_inv_atTop_zero
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with r h using by positivity
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r h
    field_simp
    linarith
  simpa only [primitive,sub_zero,show π/2/2=π/4 by ring] using! (a.sub u).div_const 2

lemma radial_int : IntegrableOn (fun r => r^2 * weight r) (Set.Ioi 0) := by
  apply integrableOn_Ioi_deriv_of_nonneg' (fun r _ => primitive_d r) _ primitive_inf
  intro r _
  unfold weight
  positivity

theorem radial_value : (∫ r in Set.Ioi 0, r^2 * weight r) = π/4 := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => primitive_d r) radial_int primitive_inf]
  simp [primitive]

#print axioms radial_value

end YMCS.Terminal.Band.Scale
end
