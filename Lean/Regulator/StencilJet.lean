import TileCoercive
import Mathlib.Analysis.Calculus.ContDiff.RCLike
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace YMCS.Torus.Squares
noncomputable section
open Cells Prediction
variable {M N P : Shape} {b l : ℕ} {I J : Type}

open Vacuum Vacuum.Forest
variable {k : ℕ+} {A H τ ε δ : ℝ}

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A single lifted stencil, independent of the periodic box.
Comparing to a zero on the same small ball gains a full factor of
the link radius even when the curvature is much smaller. -/
theorem stencil_jet (f : E → ℝ) (h : ContDiffAt ℝ 2 f 0) (j : fderiv ℝ f 0 = 0) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧
    ∀ (a : ℝ), 0 ≤ a → a ≤ r → ∀ x y : E, ‖x‖ ≤ a → ‖y‖ ≤ a → f y = 0 →
      |f x| ≤ C*a*‖x-y‖ := by
  have k : ContDiffAt ℝ 1 (fderiv ℝ f) 0 :=
    h.fderiv_right (by norm_num)
  obtain ⟨C,t,m,d⟩ := k.exists_lipschitzOnWith
  have u : ∀ᶠ y in 𝓝 (0:E), DifferentiableAt ℝ f y := by
    filter_upwards [h.eventually (by simp)] with y w
    exact w.differentiableAt (by norm_num)
  obtain ⟨r,p,o⟩ := Metric.mem_nhds_iff.mp (inter_mem m u)
  refine ⟨C,r/2,by positivity,by positivity,?_⟩
  intro a _ s x y e g z
  have l (b : E) (hb : b ∈ Metric.closedBall (0:E) a) :
      b ∈ t ∧ DifferentiableAt ℝ f b := by
    exact o (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hb).trans_lt (by linarith)))
  have v (b : E) (hb : b ∈ Metric.closedBall (0:E) a) :
      ‖fderiv ℝ f b‖ ≤ (C:ℝ)*a := by
    have q := d.dist_le_mul b (l b hb).1 0 (mem_of_mem_nhds m)
    rw [j,dist_zero_right] at q
    exact q.trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hb) (by positivity))
  have b := (convex_closedBall (0:E) a).norm_image_sub_le_of_norm_fderiv_le
    (fun w t => (l w t).2) v (Metric.mem_closedBall.mpr (by rwa [dist_zero_right] : dist y 0 ≤ a))
      (Metric.mem_closedBall.mpr (by rwa [dist_zero_right] : dist x 0 ≤ a))
  rwa [z,sub_zero,Real.norm_eq_abs] at b

end
end YMCS.Torus.Squares
