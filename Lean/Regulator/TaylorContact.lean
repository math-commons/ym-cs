import TaylorUnique

open Filter Finset Topology
open scoped Classical
namespace YMCS.Degrees
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation SeriesGradient
variable {J : Type}

namespace Jet
variable {I : Type} [Fintype I] {f g : ℝ → ℂ} {d : ℕ} (c : ℕ → ℂ)

structure Contact (d : ℕ) (f g : ℝ → ℂ) : Prop where
  polynomial : ∃ c, ∀ s : ℝ, |s| ≤ 1 → g s = poly d c s
  error : small d (fun s => f s - g s)

theorem Contact.change (a : Contact d f g) {k : ℝ → ℂ} (e : k =ᶠ[𝓝 0] f) :
    Contact d k g := by
  refine ⟨a.polynomial,a.error.congr' ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds e] with t ht
  rw [ht]

theorem Contact.scale (a : Contact d f g) (u : ℂ) :
    Contact d (fun s => u * f s) (fun s => u * g s) := by
  obtain ⟨⟨y,r⟩,k⟩ := a
  refine ⟨⟨fun i => u * y i,?_⟩,?_⟩
  · intro s v
    rw [r s v,poly,poly,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  have t := k.const_mul u
  rw [mul_zero] at t
  exact t.congr' (Eventually.of_forall fun s => by simp only [← mul_sub,mul_div_assoc])

theorem Contact.unique {k : ℝ → ℂ} (a : Contact d f g) (b : Contact d f k) :
    g 1 = k 1 := by
  obtain ⟨⟨x,i⟩,m⟩ := a
  obtain ⟨⟨y,j⟩,n⟩ := b
  have z := n.sub m
  rw [sub_zero] at z
  have e (s : ℝ) (v : |s| ≤ 1) : poly d (x-y) s = g s - k s := by
    rw [i s v,j s v,poly,poly,poly,← sum_sub_distrib]
    exact sum_congr rfl fun u _ => mul_sub _ _ _
  rw [← sub_eq_zero,← e 1 (by simp)]
  apply zero
  refine z.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0:ℝ) zero_lt_one)] with t ht
  have h : |t| ≤ 1 := by simpa [Real.norm_eq_abs] using
    (le_of_lt (show dist t 0 < 1 from ht))
  rw [e _ h,← sub_div]
  ring

end Jet
end
end YMCS.Degrees
