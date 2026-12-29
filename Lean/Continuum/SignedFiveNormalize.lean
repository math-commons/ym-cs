import SignedFiveRetained
/-! The hard cut changes the entire distribution by at most six times its exponential cost. -/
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


variable {ι : Type} [Fintype ι] {f : ι → Field N → ℂ} {v B u : ℝ}

lemma fraction_large {z : ℂ} (a : ‖z‖ ≤ 1/2) : 1/2 ≤ ‖1-z‖ := by
  have b := norm_sub_norm_le (1:ℂ) z
  rw [norm_one] at b
  linarith

lemma one_quotient (x y z : ℂ) (b : ‖z‖ ≤ 1/2) :
    ‖(x-y)/(1-z) - x‖ ≤ 2*(‖x‖*‖z‖+‖y‖) := by
  have p : 0 < ‖1-z‖ := lt_of_lt_of_le (by norm_num) (fraction_large b)
  have a : 1-z ≠ 0 := norm_pos_iff.mp p
  rw [div_sub' a,show x-y-(1-z)*x = x*z-y by ring,norm_div]
  refine (div_le_div_of_nonneg_right (norm_sub_le _ _) p.le).trans ?_
  rw [norm_mul,div_le_iff₀ p,mul_comm (2:ℝ),mul_assoc]
  exact le_mul_of_one_le_right (by positivity) (by linarith [fraction_large b])

lemma sum_quotient (x y : ι → ℂ) (z : ℂ) (b : ‖z‖ ≤ u) (l : u ≤ 1/2)
    (g : ∑ j, ‖x j‖ ≤ 2) (c : ∑ j, ‖y j‖ ≤ u) :
    ∑ j, ‖(x j-y j)/(1-z) - x j‖ ≤ 6*u := by
  refine (sum_le_sum fun j _ => one_quotient (x j) (y j) z (b.trans l)).trans ?_
  rw [← mul_sum,sum_add_distrib,← sum_mul]
  linarith only [mul_le_mul_of_nonneg_right g (norm_nonneg z),b,c]

end YMCS.Marked.Shell.LocalPhase
end
