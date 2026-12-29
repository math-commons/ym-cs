import SmallVolume
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

open Colour
open scoped ENNReal


theorem small_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → c*t^3 ≤ smallMass (t^2) := by
  obtain ⟨d,p,k⟩ := weight_min
  have r : 0 < volume.real Angular.zone := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume _ zero_lt_one).ne'
    (isCompact_closedBall _ _).measure_lt_top.ne
  have a := Angular.factor_pos volume
  refine ⟨Angular.factor volume * d * volume.real Angular.zone,by positivity,?_⟩
  intro t h b
  let T := Metric.closedBall (0:Triple) (t*1)
  have m : MeasurableSet T := measurableSet_closedBall
  have z : T ⊆ Angular.zone := Metric.closedBall_subset_closedBall (by simpa using b)
  have u : Colour.move '' T ⊆ smallSet (t^2) := by
    rintro _ ⟨x,j,rfl⟩
    have w : ‖x‖ ≤ t := by simpa [T] using j
    have e := pow_le_pow_left₀ (norm_nonneg _) w 2
    exact (Comparison.move_charge x).trans (by linarith only [e,sq_nonneg t])
  have v := measure_mono (μ := haar) u
  rw [Angular.chart_volume volume m z] at v
  have e : (∫⁻ _ in T, ENNReal.ofReal d ∂volume) ≤
      ∫⁻ x in T, ENNReal.ofReal (Angular.weight x) ∂volume :=
    setLIntegral_mono' m (fun x g => ENNReal.ofReal_le_ofReal (k x (z g)))
  rw [setLIntegral_const] at e
  have y := ENNReal.toReal_mono (measure_ne_top haar _) ((mul_le_mul_right e _).trans v)
  dsimp [T] at y
  rw [Measure.addHaar_closedBall_mul_of_pos volume (0:Triple) h,
    show Module.finrank ℝ Triple = 3 by simp [Triple,Axis],ENNReal.toReal_mul,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal p.le,
    ENNReal.toReal_ofReal a.le,ENNReal.toReal_ofReal (pow_nonneg h.le _)] at y
  exact le_trans (le_of_eq (by simp only [Angular.zone,measureReal_def]; ring)) y

end
end YMCS.Torus.Vacuum.Forest
