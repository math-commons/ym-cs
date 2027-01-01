import RadialPrimitive
import ScaleJacobian
/-!
# The profile on R³ has total mass π²
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology
namespace YMCS.Terminal.Band.Scale
variable {t : ℝ}

abbrev E3 := EuclideanSpace ℝ (Fin 3)
def profile (x : Triple) := 1 / (1+sq x)^2

lemma as_norm (x : Triple) : profile x = weight ‖WithLp.toLp 2 x‖ := by
  simp [profile,weight,sq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]

theorem profile_int : Integrable profile := by
  have h : Integrable (fun x : E3 => weight ‖x‖) := by
    rw [integrable_fun_norm_addHaar (MeasureTheory.volume : Measure E3) (f:=weight)]
    simpa using radial_int
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding] at h
  simpa only [Function.comp_def,← as_norm] using h

theorem profile_value : (∫ x, profile x) = π^2 := by
  have h : (∫ x : E3, weight ‖x‖) = π^2 := by
    rw [integral_fun_norm_addHaar _ weight]
    norm_num [Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ π*4/3),radial_value]
    ring
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding] at h
  simpa only [← as_norm] using h

#print axioms profile_value

end YMCS.Terminal.Band.Scale
end
