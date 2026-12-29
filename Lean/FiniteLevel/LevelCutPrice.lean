import LevelCutFrame
/-!
# Combined quadratic bound for the Jacobian and Gaussian discrepancy
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Cut
open YMCS.Contour
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {C η r : ℝ}
variable {j : E →L[ℝ] F} {u v : E} {hr : 0 < r}
variable (B : Frame E F)

def price (C η : ℝ) := 12*η + 3/2*(C*η)

theorem charge (hr : 0 < r) (cap : Bounded E C)
    (tiny : size u v ≤ η*r) (small : C*η ≤ 1/2) (x : E)
    {b : ℝ} (hb : 1 ≤ b) (xb : ‖x‖ ≤ b) :
    ‖fee B (shift B.inc u v hr) x‖ ≤ price C η * b^2 := by
  have n : 0 ≤ η := nonneg_of_mul_nonneg_left ((show 0 ≤ size u v by
    unfold size; positivity).trans tiny) hr
  have c := zero_le_one.trans cap.1
  have lim := (le_mul_of_one_le_left n cap.1).trans small
  let y := offset (shift B.inc u v hr) x
  have a : ‖y‖ ≤ 2*b := (length B hr tiny lim x).trans (by linarith)
  have d : ‖B.inc x - y‖ ≤ 2*η*b := by
    rw [norm_sub_rev]
    exact (close hr B.short tiny x).trans (mul_le_mul_of_nonneg_left xb (by positivity))
  have g : ‖B.g (B.inc x) - B.g y‖ ≤ 12*η*b^2 := by
    refine (B.diff _ _).trans ?_
    calc
      _ ≤ 2*(b + 2*b)*(2*η*b) :=
        mul_le_mul (by linarith [B.short x]) d (norm_nonneg _) (by linarith)
      _ = _ := by ring
  have f := (small_log B.inc hr cap tiny small x).1
  rw [fee,price,add_mul]
  exact (norm_add_le _ _).trans (add_le_add g (f.trans
    (le_mul_of_one_le_right (by positivity) (by nlinarith))))

#print axioms charge

end Cut

end YMCS.Level.PureGuard
