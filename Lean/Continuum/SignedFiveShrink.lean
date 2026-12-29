import SignedFiveGapPrice
import SignedFiveRoom
/-! The pressure correction for all empty intervals is proportional to the occupied fraction. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
open Real
variable {i s d g a b u : ℕ} {C δ : ℝ}

lemma exp_log_gap {x y L C : ℝ} (e : exp x - exp y ≤ L) (b : |y| ≤ C) (u : 0 ≤ L) :
    x-y ≤ L * exp C := by
  have z := Real.log_le_sub_one_of_pos (exp_pos (x-y))
  rw [Real.log_exp] at z
  refine z.trans ?_
  rw [show exp (x-y)-1 = (exp x-exp y)*exp (-y) by
    rw [sub_mul,← exp_add,← exp_add,add_neg_cancel,exp_zero,sub_eq_add_neg x y]]
  exact (mul_le_mul_of_nonneg_right e (exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ((neg_le_abs _).trans b)) u)

lemma split_price (k : ℤ) (a b w : ℕ) (h : s = g+u) (p : 0 < s) :
    penalty β k s g a b = penalty β k w g a b - penalty β k w s a b +
      (u:ℝ)/s * penalty β k w s a b := by
  have e : (s:ℝ) = g+u := by exact_mod_cast h
  have y : 0 < (s:ℝ) := by exact_mod_cast p
  have v (z : ℝ) : (g:ℝ)/s*z + (u:ℝ)/s*z = z := by
    rw [← add_mul,← add_div,← e,div_self y.ne',one_mul]
  have x : penalty β k s g a b = penalty β k w g a b - (g:ℝ)/s * penalty β k w s a b := by
    simp only [penalty,resizeLog]
    rw [mul_sub,← mul_assoc ((g:ℝ)/s),← mul_div_assoc,div_mul_cancel₀ _ y.ne']
    ring
  rw [x]
  linarith only [v (penalty β k w s a b)]

end YMCS.Marked.Shell.LocalPhase
end
