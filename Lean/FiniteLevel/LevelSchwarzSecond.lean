import LevelSchwarzRemainder
/-!
# A dimension-free quadratic error with the original coefficient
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
theorem Control.second (h : Control f r B) (hc : ‖c‖ ≤ r) (hy : ‖y‖ ≤ 2*r) :
    ‖rest f c (c+y)‖ ≤ B*‖y‖^2 := by
  have p := h.pos
  have hp : c+y ∈ ball c (3*r) := by
    rw [mem_ball,dist_eq_norm_sub,add_sub_cancel_left]
    linarith
  have x := (h.reg c (by linarith)).differentiableAt.hasFDerivAt.isLittleO
  have z := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n:=1)
    (fun t ht => (h.regular hc ht).differentiableAt.differentiableWithinAt)
    (h.bound hc) (by
      simp only [rest_self,sub_zero,pow_one,Asymptotics.isLittleO_norm_right]
      exact x) hp
  rw [rest_self,dist_zero_right,dist_eq_norm_sub,add_sub_cancel_left] at z
  refine z.trans_eq ?_
  norm_num
  field_simp
  ring

#print axioms Control.second

end Schwarz

end YMCS.Level.PureGuard
