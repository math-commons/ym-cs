import LevelCutUnit
/-!
# A smooth interior shift fixing the boundary of every real ball
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Cut
open YMCS.Contour
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {C η r : ℝ}
variable (j : E →L[ℝ] F) (hr : 0 < r) (u v : E)

def dil (r : ℝ) : E →L[ℝ] E := r⁻¹ • ContinuousLinearMap.id ℝ E

omit [FiniteDimensional ℝ E] in
include hr in
lemma scale (x : E) : ‖dil r x‖ = ‖x‖/r := by
  change ‖r⁻¹ • x‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),div_eq_inv_mul]

def shift (hr : 0 < r) : Shift E F where
  K := Metric.closedBall 0 r
  compact := isCompact_closedBall _ _
  χ x := unit E (dil r x)
  grad x := (fderiv ℝ (unit E) (dil r x)).comp (dil r)
  smooth x := by
    have d := (show ContDiff ℝ 1 (unit E) from (unit E).contDiff).differentiable one_ne_zero
    exact (d _).hasFDerivAt.comp x (dil r).hasFDerivAt
  cont := by
    have c : Continuous (fderiv ℝ (unit E)) :=
      (show ContDiff ℝ 1 (unit E) from (unit E).contDiff).continuous_fderiv one_ne_zero
    exact (c.comp (dil r).continuous).clm_comp continuous_const
  vanish x h := by
    apply (unit E).zero_of_le_dist
    rw [dist_zero_right,scale hr,le_div_iff₀ hr]
    simp only [Metric.mem_closedBall,dist_zero_right,not_le] at h
    simpa [unit] using h.le
  embed := j
  u := u
  v := v

#print axioms shift

end Cut

end YMCS.Level.PureGuard
