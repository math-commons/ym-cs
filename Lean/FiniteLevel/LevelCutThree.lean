import LevelCutDot
/-!
# Analytic extension and exact completion of the Gaussian square
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Cut
open YMCS.Contour
open YMCS.Torus YMCS.Torus.Vacuum
theorem entire (w : Space) : AnalyticAt ℂ quad w := by
  have c (i : Axis) : AnalyticAt ℂ (fun x : Space => x i) w :=
    (ContinuousLinearMap.proj i : Space →L[ℂ] ℂ).analyticAt _
  unfold quad dot
  have h : AnalyticAt ℂ (fun y : Space => ∑ i, y i * y i) w :=
    Finset.analyticAt_fun_sum _ (fun i _ => (c i).mul (c i))
  exact h.div analyticAt_const (by norm_num)

theorem diff (y w : Space) : ‖quad y - quad w‖ ≤ 2 * (‖y‖+‖w‖) * ‖y-w‖ := by
  have e : quad y - quad w = dot (y+w) (y-w) / 2 := by
    rw [quad,quad,← sub_div,dot,dot,dot,← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  rw [e,norm_div,Complex.norm_ofNat]
  have a := dot_le (y+w) (y-w)
  have b := mul_le_mul_of_nonneg_right (norm_add_le y w) (norm_nonneg (y-w))
  linarith [show 0 ≤ (‖y‖+‖w‖)*‖y-w‖ by positivity]

def three : Frame Colour.Triple Space := ⟨inject,short,quad,entire,real_quad,diff⟩

theorem complete (q y : Space) : dot q y - quad y = quad q - quad (y-q) := by
  unfold quad dot
  simp only [Pi.sub_apply]
  rw [← sub_div]
  rw [← sum_sub_distrib]
  rw [sum_div,sum_div,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

#print axioms three
#print axioms complete

end Cut

end YMCS.Level.PureGuard
