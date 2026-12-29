import DegreeRay

open Filter Finset Topology
open scoped Classical
namespace YMCS.Degrees
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost MeanSeries Evaluation
variable {J : Type*}

variable (u : J → ℝ) (h : ∀ j, |u j| ≤ 1)
include h

theorem beginning (F : Series J) {x : ℝ} (hx : |x| ≤ 1) :
    ray u F x = ray u F 0 + ray u (fromDegree 1 F) x := by
  have e : ray u (fromDegree 1 F) 0 = 0 := by
    simpa using ray_bound u h F 1 (x := 0) (by simp)
  have p := split_ray u h F 0 (x := 0) (by simp)
  rw [whole,part_ray,e,add_zero,pow_zero,one_mul] at p
  have q := split_ray u h F 0 hx
  rw [whole,part_ray,pow_zero,one_mul,← p] at q
  exact q

theorem polynomial (F : Series J) {x : ℝ} (hx : |x| ≤ 1) :
    ray u F x = ray u F 0 + (x:ℂ) * ray u (degreePart 1 F) 1 +
      (x:ℂ)^2 * ray u (degreePart 2 F) 1 + ray u (fromDegree 3 F) x := by
  rw [beginning u h F hx,split_ray u h F 1 hx,split_ray u h F 2 hx,part_ray,part_ray u F 2 x]
  ring

theorem vanish (F : Series J) :
    Tendsto (fun x : ℝ => ray u (fromDegree 3 F) x / (x:ℂ)^2) (𝓝[≠] 0) (𝓝 0) := by
  have p : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine squeeze_zero_norm' (a := fun x : ℝ => |x| * ‖F‖) ?_ (by simpa using p.abs.mul_const ‖F‖)
  filter_upwards [p.abs.eventually (gt_mem_nhds (by simp : |(0:ℝ)| < 1)),self_mem_nhdsWithin]
    with x hx hx0
  have e : x ≠ 0 := hx0
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,div_le_iff₀ (by positivity)]
  exact (ray_bound u h F 3 (x := x) hx.le).trans_eq (by ring)

end
end YMCS.Degrees
