import CubicRay

open Filter Finset Topology
open scoped Classical
namespace YMCS.Degrees
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost MeanSeries Evaluation
variable {J : Type*}


theorem identify (f : ℝ → ℝ) (q : ℝ) (L Q : ℂ) (R : ℝ → ℂ)
    (p : Tendsto (fun x : ℝ => 2 * (f x - f 0) / x^2) (𝓝[≠] 0) (𝓝 q))
    (r : Tendsto (fun x : ℝ => R x / (x:ℂ)^2) (𝓝[≠] 0) (𝓝 0))
    (e : ∀ x : ℝ, |x| ≤ 1 → ↑(f x) =
      (f 0:ℂ) + (x:ℂ)*L + (x:ℂ)^2*Q + R x) :
    L = 0 ∧ Q = (q:ℂ)/2 := by
  have i : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have j : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[≠] 0) (𝓝 0) :=
    by simpa using (Complex.continuous_ofReal.tendsto _).comp i
  have b : Tendsto (fun x : ℝ => ((f x:ℂ) - f 0) / (x:ℂ)^2 - R x / (x:ℂ)^2)
      (𝓝[≠] 0) (𝓝 ((q:ℂ)/2)) := by
    have a := (((Complex.continuous_ofReal.tendsto _).comp p).div_const (2:ℂ)).sub r
    rw [sub_zero] at a
    refine a.congr' (Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply,Complex.ofReal_div,Complex.ofReal_mul,
      Complex.ofReal_ofNat,Complex.ofReal_pow,Complex.ofReal_sub]
    ring
  have t : Tendsto (fun x : ℝ => L/(x:ℂ) + Q) (𝓝[≠] 0) (𝓝 ((q:ℂ)/2)) := by
    refine b.congr' ?_
    filter_upwards [i.abs.eventually (gt_mem_nhds (by simp : |(0:ℝ)| < 1)),self_mem_nhdsWithin]
      with x hx hx0
    have k : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
    rw [e x hx.le]
    field_simp
    ring
  have l : L = 0 := by
    have a := j.mul (t.sub_const Q)
    rw [zero_mul] at a
    apply tendsto_nhds_unique (tendsto_const_nhds (x := L)) (a.congr' _)
    filter_upwards [self_mem_nhdsWithin] with x hx
    have k : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    rw [add_sub_cancel_right,mul_div_cancel₀ _ k]
  refine ⟨l,tendsto_nhds_unique (tendsto_const_nhds (f := 𝓝[≠] (0:ℝ))) ?_⟩
  simpa [l] using t

end
end YMCS.Degrees
