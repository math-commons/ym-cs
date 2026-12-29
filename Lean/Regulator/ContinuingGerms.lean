import AnalyticEvaluation
open Finset Filter Topology
open scoped ContDiff Classical
namespace YMCS.SeriesGradient
noncomputable section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {r s : ℝ}

theorem continue_real {u v : E → G} (p : 0 < r)
    (a : ∀ x, ‖x‖ < r → ContDiffAt ℝ ω u x)
    (b : ∀ x, ‖x‖ < r → ContDiffAt ℝ ω v x)
    (c : ∀ᶠ x in 𝓝 (0 : E), u x = v x) {x : E} (d : ‖x‖ < r) : u x = v x := by
  have A : AnalyticOnNhd ℝ u (Metric.ball 0 r) :=
    fun y hy => (a y (by simpa using hy)).analyticAt
  have B : AnalyticOnNhd ℝ v (Metric.ball 0 r) :=
    fun y hy => (b y (by simpa using hy)).analyticAt
  exact A.eqOn_of_preconnected_of_eventuallyEq B (convex_ball _ _).isPreconnected
    (Metric.mem_ball_self p) c (by simpa using d : x ∈ Metric.ball 0 r)

/-- No uniform bound on the radii witnessing the two successive germ statements
is required. The common disks come from the analytic representatives. -/
theorem continue_product {u v : E → F → G} (p : 0 < r) (q : 0 < s)
    (h : ∀ a b, ‖a‖ < r → ‖b‖ < s →
      ContDiffAt ℝ ω (u a) b ∧ ContDiffAt ℝ ω (v a) b ∧
      ContDiffAt ℝ ω (fun x => u x b) a ∧ ContDiffAt ℝ ω (fun x => v x b) a)
    (c : ∀ᶠ a in 𝓝 (0 : E), ∀ᶠ b in 𝓝 (0 : F), u a b = v a b)
    {a : E} {b : F} (d : ‖a‖ < r) (e : ‖b‖ < s) : u a b = v a b := by
  refine continue_real (u := fun x => u x b) (v := fun x => v x b) p
    (fun x hx => (h x b hx e).2.2.1) (fun x hx => (h x b hx e).2.2.2) ?_ d
  filter_upwards [c,Metric.ball_mem_nhds (0:E) p] with x hx m
  have t : ‖x‖ < r := by simpa using m
  exact continue_real q (fun y hy => (h x y t hy).1) (fun y hy => (h x y t hy).2.1) hx e

end
end YMCS.SeriesGradient
