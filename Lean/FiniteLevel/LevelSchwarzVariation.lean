import LevelSchwarzFirst
/-!
# Supremum norm contraction bound for the analytic first variation
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Schwarz
open Metric Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r B : ℝ} {c d y : E} {f : E → ℂ}
theorem Control.variation (h : Control f r B) (hc : ‖c‖ ≤ r) (hd : ‖d‖ ≤ r) :
    ‖fderiv ℂ f d - fderiv ℂ f c‖ ≤ 2*B * ‖d-c‖ := by
  have p := h.pos
  have n := h.nn
  have y (x : E) (hx : x ∈ ball c (3*r)) : ‖x‖ ≤ 4*r := by linarith [reach hx]
  have reg : DifferentiableOn ℂ (fderiv ℂ f) (ball c (3*r)) :=
    fun x hx => (h.reg x (by linarith [y x hx])).fderiv.differentiableAt.differentiableWithinAt
  have m : MapsTo (fderiv ℂ f) (ball c (3*r)) (closedBall (fderiv ℂ f c) (4*B*r)) := by
    intro x hx
    rw [mem_closedBall,dist_eq_norm_sub]
    exact (norm_sub_le _ _).trans (by linarith [h.first (y x hx),h.first (c:=c) (by linarith)])
  have i : d ∈ ball c (3*r) := by
    rw [mem_ball,dist_eq_norm_sub]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have a := Complex.dist_le_div_mul_dist_of_mapsTo_ball reg m i
  rw [dist_eq_norm_sub,dist_eq_norm_sub] at a
  refine a.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [div_le_iff₀ (by positivity)]
  nlinarith

#print axioms Control.variation

end Schwarz

end YMCS.Level.PureGuard
