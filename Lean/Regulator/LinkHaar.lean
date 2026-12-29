import AngularImage
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Angular
open Colour
noncomputable section

open scoped ENNReal

lemma positive_integral {E : Type} [MeasurableSpace E] {μ : Measure E} {s : Set E}
    (ms : MeasurableSet s) (a : 0 < μ s) {f : E → ℝ} (mf : Measurable f)
    (p : ∀ x ∈ s, 0 < f x) :
    0 < ∫⁻ x in s, ENNReal.ofReal (f x) ∂μ := by
  rw [lintegral_pos_iff_support mf.ennreal_ofReal]
  have h : s ⊆ Function.support (fun x => ENNReal.ofReal (f x)) :=
    fun x hx => (ENNReal.ofReal_pos.mpr (p x hx)).ne'
  exact lt_of_lt_of_le (by rwa [Measure.restrict_apply ms,Set.inter_self])
    (measure_mono h)

lemma power_positive : 0 < power := by
  refine positive_integral (μ := volume) (s := Set.Icc (1:ℝ) 2) measurableSet_Icc
    (by rw [Real.volume_Icc]; norm_num) (f := fun r => r^3) (by fun_prop) ?_
  exact fun _ h => pow_pos (zero_lt_one.trans_le h.1) _

lemma power_finite : power ≠ ∞ := by
  have i : IntegrableOn (fun x : ℝ => x^3) (Set.Icc 1 2) volume :=
    (continuous_id.pow 3).continuousOn.integrableOn_compact isCompact_Icc
  exact (lt_of_le_of_lt (lintegral_mono fun x => Real.ofReal_le_enorm (x^3)) i.2).ne

variable (ν : Measure Triple) [ν.IsAddHaarMeasure]

theorem shell_positive : 0 < (volume.prod ν) shell := by
  have h : 0 < ∫⁻ x in zone, ENNReal.ofReal (weight x) ∂ν :=
    positive_integral measurableSet_closedBall
      (Metric.measure_closedBall_pos ν _ zero_lt_one) weight_cont.measurable
        fun _ b => pow_pos (positive b) _
  have a := ENNReal.mul_pos power_positive.ne' h.ne'
  rw [← strip_volume ν (T := zone) measurableSet_closedBall (Set.Subset.refl zone)] at a
  exact a.trans_le (measure_mono
    (Set.image_mono (Set.prod_mono_right (Set.subset_univ _))))

def factor (ν : Measure Triple) := (power / (volume.prod ν) shell).toReal

lemma factor_pos : 0 < factor ν :=
  ENNReal.toReal_pos (ENNReal.div_ne_zero.mpr
    ⟨power_positive.ne',compact_shell.measure_lt_top.ne⟩)
    (ENNReal.div_ne_top power_finite (shell_positive ν).ne')

/-- Actual probability Haar measure on a Borel subset of the one-radian
chart. The fixed positive factor uses the supplied additive Haar measure. -/
theorem chart_volume {T : Set Triple} (m : MeasurableSet T) (h : T ⊆ zone) :
    haar (move '' T) =
      ENNReal.ofReal (factor ν) * ∫⁻ x in T, ENNReal.ofReal (weight x) ∂ν := by
  have a := angular_fraction (volume.prod ν) (shell_positive ν).ne'
    (m.image_of_continuousOn_injOn cont_move.continuousOn (move_inj.mono h))
  rw [strip_volume ν m h] at a
  rw [factor,ENNReal.ofReal_toReal (ENNReal.div_ne_top power_finite (shell_positive ν).ne')]
  apply (ENNReal.mul_left_inj (shell_positive ν).ne' compact_shell.measure_lt_top.ne).mp
  rw [← a,div_eq_mul_inv,mul_assoc,mul_assoc,mul_left_comm _ _ ((volume.prod ν) shell),
    ENNReal.inv_mul_cancel (shell_positive ν).ne' compact_shell.measure_lt_top.ne,mul_one]

end
end YMCS.Torus.Vacuum.Angular
