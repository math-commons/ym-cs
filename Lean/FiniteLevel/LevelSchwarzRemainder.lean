import LevelSchwarzVariation
/-!
# Bound for the Taylor remainder on the intermediate ball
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
def rest (f : E → ℂ) (c x : E) := f x - f c - fderiv ℂ f c (x-c)

@[simp] lemma rest_self (f : E → ℂ) (c : E) : rest f c c = 0 := by simp [rest]

theorem Control.regular (h : Control f r B) (hc : ‖c‖ ≤ r) {x : E}
    (hx : x ∈ ball c (3*r)) : AnalyticAt ℂ (rest f c) x := by
  have p := h.pos
  have d : AnalyticAt ℂ (fun z => z-c) x := analyticAt_id.sub analyticAt_const
  exact ((h.reg x (by linarith [reach hx])).sub analyticAt_const).sub
    (((fderiv ℂ f c).analyticAt _).comp d)

theorem Control.bound (h : Control f r B) (hc : ‖c‖ ≤ r) :
    MapsTo (rest f c) (ball c (3*r)) (closedBall (rest f c c) (9*B*r^2)) := by
  intro x hx
  have p := h.pos
  have n := h.nn
  rw [mem_closedBall,rest_self,dist_zero_right,rest]
  have b : ‖x-c‖ < 3*r := by simpa [mem_ball,dist_eq_norm_sub] using hx
  have g := (fderiv ℂ f c).le_opNorm (x-c)
  have v := mul_le_mul (h.first (c:=c) (by linarith)) b.le (norm_nonneg _) (by positivity)
  have a := h.bd x (by linarith [reach hx])
  have t := h.bd c (by linarith)
  apply (norm_sub_le _ _).trans
  linarith [norm_sub_le (f x) (f c), mul_nonneg n (sq_nonneg r)]

#print axioms Control.regular
#print axioms Control.bound

end Schwarz

end YMCS.Level.PureGuard
