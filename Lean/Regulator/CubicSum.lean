import CubicLimit

open Filter Finset Topology
open scoped Classical
namespace YMCS.Degrees
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost MeanSeries Evaluation
variable {J : Type*}


variable {I : Type*} [Fintype I] (F : I → Series J)
  (u : J → ℝ) (h : ∀ j, |u j| ≤ 1)

include h
/-- Only the sum has a stationary point. No individual interaction
is required to have vanishing first variation. -/
theorem subtract_three (f : ℝ → ℝ) (q : ℝ)
    (p : Tendsto (fun x : ℝ => 2 * (f x - f 0) / x^2) (𝓝[≠] 0) (𝓝 q))
    (r : ∀ (x : ℝ) (hx : |x| ≤ 1),
      ∑ i, evaluate (unitPoint (x • u) (inside u h hx)) (F i) = ↑(f x)) :
    ∑ i, evaluate (unitPoint u h) (fromDegree 3 (F i)) =
      (f 1:ℂ) - (f 0:ℂ) - (q:ℂ)/2 := by
  let L := ∑ i, ray u (degreePart 1 (F i)) 1
  let Q := ∑ i, ray u (degreePart 2 (F i)) 1
  let R (x : ℝ) := ∑ i, ray u (fromDegree 3 (F i)) x
  have t (x : ℝ) (hx : |x| ≤ 1) : ∑ i, ray u (F i) x = ↑(f x) := by
    simp only [on_ray u _ x (inside u h hx)]
    exact r x hx
  have e (x : ℝ) (hx : |x| ≤ 1) :
      ↑(f x) = (f 0:ℂ) + (x:ℂ)*L + (x:ℂ)^2*Q + R x := by
    rw [← t x hx,← t 0 (by simp)]
    simp only [L,Q,R,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => polynomial u h (F i) hx
  have b : Tendsto (fun x : ℝ => R x / (x:ℂ)^2) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [R,Finset.sum_div,sum_const_zero] using
      (tendsto_finsetSum univ (fun i _ => vanish u h (F i)))
  obtain ⟨lb,qb⟩ := identify f q L Q R p b e
  have y := e 1 (by simp)
  rw [lb,qb,Complex.ofReal_one,one_pow,one_mul,one_mul,add_zero] at y
  simp only [← unit u h]
  change R 1 = _
  rw [y]
  ring

theorem subtract_one (D : Series J) :
    evaluate (unitPoint u h) (fromDegree 1 D) =
      evaluate (unitPoint u h) D - evaluate (unitPoint 0 (by simp)) D := by
  have t := beginning u h D (x := 1) (by simp)
  rw [unit u h,unit u h,on_ray u D 0 (by simp)] at t
  simp only [zero_smul] at t
  rw [t,add_sub_cancel_left]

end
end YMCS.Degrees
