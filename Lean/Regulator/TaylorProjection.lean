import TaylorContact

open Filter Finset Topology
open scoped Classical
namespace YMCS.Degrees
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation SeriesGradient
variable {J : Type}

namespace Jet
variable {I : Type} [Fintype I] {f g : ℝ → ℂ} {d : ℕ} (c : ℕ → ℂ)

variable (X : I → Series J) (u : J → ℝ) (h : ∀ j, |u j| ≤ 1)

lemma heads (F : Series J) (n : ℕ) :
    F = ∑ i ∈ range n, degreePart i F + fromDegree n F := by
  induction n with
  | zero => simp [Degrees.whole]
  | succ m ih =>
    rw [sum_range_succ,add_assoc,← split_off]
    exact ih

def truncate (X : I → Series J) (d : ℕ) (j : I) := X j - fromDegree (d+1) (X j)

include h
omit [Fintype I] in
lemma single_ray (F : Series J) (n : ℕ) {s : ℝ} (e : |s| ≤ 1) :
    evaluateReal (F - fromDegree (n+1) F) (s • u) =
       poly n (fun i => evaluateReal (degreePart i F) u) s := by
  have k : F - fromDegree (n+1) F = ∑ i ∈ range (n+1), degreePart i F :=
    sub_eq_of_eq_add (heads F _)
  rw [k,eval_eq _ _ (inside u h e),map_sum,poly]
  refine sum_congr rfl fun i _ => ?_
  rw [← on_ray,part_ray,unit u h,eval_eq _ _ h]

theorem project (n : ℕ) :
    Contact n (fun t => SeriesGradient.total X (t • u))
      (fun t => SeriesGradient.total (truncate X n) (t • u)) := by
  refine ⟨⟨fun i => ∑ j, evaluateReal (degreePart i (X j)) u,?_⟩,?_⟩
  · intro s e
    simp only [SeriesGradient.total,truncate,single_ray u h _ n e,poly,mul_sum]
    rw [sum_comm]
  have t := total_error u h (fun j => order_cut (X j) (n+1))
  refine t.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0:ℝ) zero_lt_one)] with s hs
  have a : |s| ≤ 1 := by simpa [Real.norm_eq_abs] using
    (le_of_lt (show dist s 0 < 1 from hs))
  simp only [SeriesGradient.total,truncate,eval_eq _ _ (inside u h a),map_sub,sum_sub_distrib,
    sub_sub_cancel]

end Jet
end
end YMCS.Degrees
