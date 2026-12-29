import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.FDeriv.Analytic
/-!
# One analytic supremum gives a first variation bound on the inner four fifths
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
structure Control (f : E → ℂ) (r B : ℝ) : Prop where
  pos : 0 < r
  nn : 0 ≤ B
  reg : ∀ y, ‖y‖ < 5*r → AnalyticAt ℂ f y
  bd : ∀ y, ‖y‖ < 5*r → ‖f y‖ ≤ B*r^2

omit [NormedSpace ℂ E] in
lemma reach {R : ℝ} (h : y ∈ ball c R) : ‖y‖ < R + ‖c‖ :=
  (norm_le_norm_sub_add y c).trans_lt (add_lt_add_left (by
    simpa [Metric.mem_ball,dist_eq_norm_sub] using h : ‖y-c‖ < R) _)

theorem Control.first (h : Control f r B) (hc : ‖c‖ ≤ 4*r) :
    ‖fderiv ℂ f c‖ ≤ 2*B*r := by
  have p := h.pos
  have y (x : E) (hx : x ∈ ball c r) : ‖x‖ < 5*r := by linarith [reach hx]
  have d : DifferentiableOn ℂ f (ball c r) :=
    fun x hx => (h.reg _ (y x hx)).differentiableAt.differentiableWithinAt
  have m : MapsTo f (ball c r) (closedBall (f c) (2*B*r^2)) := by
    intro x hx
    rw [mem_closedBall,dist_eq_norm_sub]
    exact (norm_sub_le _ _).trans (by linarith [h.bd x (y x hx),h.bd c (by linarith)])
  refine (Complex.norm_fderiv_le_div_of_mapsTo_ball d m p).trans_eq ?_
  field_simp

#print axioms Control.first

end Schwarz

end YMCS.Level.PureGuard
