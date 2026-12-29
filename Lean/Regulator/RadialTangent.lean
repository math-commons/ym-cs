import ConeDerivative
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Angular
open Colour
noncomputable section


lemma radial_zero :
    HasFDerivAt radial (ContinuousLinearMap.inr ℝ ℝ Triple) 0 := by
  have a : HasFDerivAt Real.cos (0 : ℝ →L[ℝ] ℝ) 0 := by
    simpa using (Real.hasDerivAt_cos 0).hasFDerivAt
  have c : HasFDerivAt (fun x : Triple => Real.cos ‖x‖) (0 : Triple →L[ℝ] ℝ) 0 := by
    have t := (hasFDerivAt_iff_tendsto.mp a).comp
      (show Tendsto (fun x : Triple => ‖x‖) (𝓝 0) (𝓝 0) by
        simpa using continuous_norm.tendsto (0:Triple))
    simpa [hasFDerivAt_iff_tendsto,Function.comp_def] using t
  have b : HasFDerivAt (fun x : Triple => Real.sinc ‖x‖ • x)
      (ContinuousLinearMap.id ℝ Triple) 0 := by
    rw [hasFDerivAt_iff_tendsto]
    have t : Tendsto (fun x : Triple => ‖Real.sinc ‖x‖ - 1‖) (𝓝 0) (𝓝 0) := by
      simpa using ((Real.continuous_sinc.comp continuous_norm).sub
        (continuous_const (y := (1:ℝ)))).norm.tendsto (0:Triple)
    refine t.congr fun x => ?_
    simp only [smul_zero,sub_zero,ContinuousLinearMap.id_apply]
    rw [show Real.sinc ‖x‖ • x - x = (Real.sinc ‖x‖ - 1) • x by rw [sub_smul,one_smul],norm_smul]
    by_cases e : x = 0
    · simp [e]
    have k := norm_pos_iff.mpr e
    field_simp
  exact c.prodMk b

lemma sinc_derivative {u : ℝ} (h : u ≠ 0) :
    HasDerivAt Real.sinc ((Real.cos u - Real.sinc u)/u) u := by
  have d := (Real.hasDerivAt_sin u).div (hasDerivAt_id' u) h
  rw [show (Real.cos u - Real.sinc u)/u = (Real.cos u * u - Real.sin u * 1)/u^2 by
    rw [Real.sinc_of_ne_zero h]; field_simp]
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds h] with y hy using Real.sinc_of_ne_zero hy

/-- Differentiate the radial parametrization also at the origin. -/
theorem radial_diff (x : Triple) :
    ∃ A : Triple →L[ℝ] Four, HasFDerivAt radial A x ∧ ∀ y,
      A y = (-Real.sinc ‖x‖ * inner ℝ x y,Real.sinc ‖x‖ • y +
        (((Real.cos ‖x‖-Real.sinc ‖x‖)/‖x‖^2)*inner ℝ x y) • x) := by
  by_cases e : x = 0
  · subst x
    exact ⟨_,radial_zero,fun y => by simp⟩
  have p := norm_pos_iff.mpr e
  have n := (hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.sqrt
    (show ‖id x‖^2 ≠ 0 by simp [e])
  simp only [id_eq,Real.sqrt_sq (norm_nonneg _)] at n
  have d := (sinc_derivative p.ne').comp_hasFDerivAt x n
  refine ⟨_,n.cos.prodMk (d.smul (hasFDerivAt_id x)),fun y => ?_⟩
  apply Prod.ext
  · simp [← sinc_id ‖x‖]
    field_simp
  · simp [smul_smul]
    congr 1
    field_simp


end
end YMCS.Torus.Vacuum.Angular
