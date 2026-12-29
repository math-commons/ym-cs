import DilatedTail

open Filter Finset Topology
open scoped Classical
namespace YMCS.Degrees
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost MeanSeries Evaluation
variable {J : Type*}


open scoped ContDiff
variable (u : J → ℝ) (h : ∀ j, |u j| ≤ 1)
include h

theorem ray_derivative (F : Series J) :
    HasDerivAt (ray u F) (ray u (degreePart 1 F) 1) 0 := by
  have p : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have v : Tendsto (fun x : ℝ => ray u (fromDegree 2 F) x / (x:ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x : ℝ => |x| * ‖F‖) ?_ (by simpa using p.abs.mul_const ‖F‖)
    filter_upwards [p.abs.eventually (gt_mem_nhds (by simp : |(0:ℝ)| < 1)),self_mem_nhdsWithin]
      with x hx hx0
    have e : x ≠ 0 := hx0
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,div_le_iff₀ (by positivity)]
    exact (ray_bound u h F 2 (x := x) hx.le).trans_eq (by ring)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have t := v.const_add (ray u (degreePart 1 F) 1)
  rw [add_zero] at t
  refine t.congr' ?_
  filter_upwards [p.abs.eventually (gt_mem_nhds (by simp : |(0:ℝ)| < 1)),self_mem_nhdsWithin]
    with x hx hx0
  have e : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
  have a : |x| ≤ 1 := hx.le
  rw [zero_add,beginning u h F a,split_ray u h F 1 a,part_ray u F 1 x,Complex.real_smul,Complex.ofReal_inv]
  field_simp
  ring

variable {J : Type} [Fintype J]

omit h in
lemma tail_read {f : (J → ℝ) → ℂ} {R : ℝ} {F : Series J} (t : LocalTaylor.Realizes f R F)
    (a : ContDiffAt ℝ ω f 0) (z : f 0 = 0) (w : J → ℝ) (hw : ∀ i, |w i| ≤ 1)
    {y : ℝ} (p : 0 ≤ y) (b : y ≤ 1) :
    evaluate (unitPoint w hw) (dilate y (fromDegree 2 F)) =
      f ((y*R) • w) - (y*R) • (fderiv ℝ f 0 w) := by
  have eq (x : ℝ) (hx : |x| ≤ 1) : ray w F x = f (x • R • w) := by
    rw [on_ray w F x (inside w hw hx),t _ _,smul_comm]
  have d : HasFDerivAt f (fderiv ℝ f 0) ((0:ℝ) • R • w) := by
    rw [zero_smul]
    exact (a.differentiableAt (by simp)).hasFDerivAt
  have l := d.comp_hasDerivAt 0 (Torus.Vacuum.Slice.ray_linear (R • w))
  have k := (ray_derivative w hw F).unique (l.congr_of_eventuallyEq (by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) zero_lt_one] with x hx
    exact eq x (by simpa [Metric.mem_ball,Real.norm_eq_abs] using
      (show dist x 0 ≤ 1 from le_of_lt hx))))
  have n := eq 0 (by simp)
  rw [zero_smul,z] at n
  have h₀ : |y| ≤ 1 := by rwa [abs_of_nonneg p]
  have r := eq y h₀
  rw [beginning w hw F h₀,n,zero_add,split_ray w hw F 1 h₀,part_ray,k,pow_one] at r
  rw [dilate_read p b,← smul_smul,← r,← smul_smul,map_smul,Complex.real_smul,Complex.real_smul]
  ring

end
end YMCS.Degrees
