import OneLinkTube
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

open Colour
open scoped ENNReal


abbrev slab : Measure Angular.Four := (volume : Measure ℝ).prod (volume : Measure Triple)

lemma positive_slab : 0 < slab.real Angular.shell :=
  ENNReal.toReal_pos (Angular.shell_positive volume).ne' Angular.compact_shell.measure_lt_top.ne

theorem small_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → smallMass (t^2) ≤ C*t^3 := by
  let b := Metric.closedBall (0:Triple) 3
  have u : 0 < volume.real b := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume _ (by norm_num : (0:ℝ)<3)).ne'
    (isCompact_closedBall _ _).measure_lt_top.ne
  refine ⟨4 * volume.real b / slab.real Angular.shell,
    div_pos (by positivity) positive_slab,?_⟩
  intro t h
  have e := Angular.angular_fraction ((volume : Measure ℝ).prod (volume : Measure Triple))
    (Angular.shell_positive volume).ne' (small_meas (t^2))
  have d := measure_mono (μ := slab) (tube h)
  have n : slab (Set.Icc (-2:ℝ) 2 ×ˢ Metric.closedBall (0:Triple) (t*3)) ≠ ⊤ :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).measure_lt_top.ne
  have c := ENNReal.toReal_mono n d
  unfold slab at c
  rw [e,Measure.prod_prod,Real.volume_Icc,Measure.addHaar_closedBall_mul_of_pos
    volume (0:Triple) h,show Module.finrank ℝ Triple = 3 by simp [Triple,Axis],
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2 - -2),
    ENNReal.toReal_ofReal (pow_nonneg h.le _)] at c
  rw [div_mul_eq_mul_div,le_div_iff₀ positive_slab]
  refine c.trans_eq ?_
  unfold b
  simp only [measureReal_def]
  ring

lemma weight_min :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Angular.zone, c ≤ Angular.weight x := by
  obtain ⟨x,h,e⟩ := (isCompact_closedBall (0:Triple) 1).exists_isMinOn
    ⟨0,Metric.mem_closedBall_self zero_le_one⟩ Angular.weight_cont.continuousOn
  exact ⟨_,pow_pos (Angular.positive h) _,fun _ v => e v⟩

end
end YMCS.Torus.Vacuum.Forest
