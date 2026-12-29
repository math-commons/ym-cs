import LevelZeroBranch
import LevelZeroShrink
/-!
# A bounded normalized logarithm from a positive-axis price and no zeros
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
namespace ZeroFree
open Metric
variable {R B D a c : ℝ} {F T : ℂ → ℂ} {z w : ℂ}
theorem logarithm (hR : 0 < R) (hB : 0 < B) (d : DifferentiableOn ℂ T (ball 0 (2*R)))
    (nz : ∀ z ∈ ball (0:ℂ) (2*R), T z ≠ 0)
    (origin : T 0 = Complex.exp a)
    (h : ∀ z ∈ ball (0:ℂ) (2*R), ‖T z‖ ≤ exp a * exp B) :
    ∃ F, DifferentiableOn ℂ F (ball 0 R) ∧
      (∀ z ∈ ball (0:ℂ) R, T z = Complex.exp (a + F z)) ∧
      ∀ z ∈ ball (0:ℂ) R, ‖F z‖ ≤ 2*B := by
  obtain ⟨L,dl,q⟩ := branch (by positivity) d nz
  have h₀ := (q 0 (mem_ball_self (by positivity))).trans origin
  let F (z : ℂ) := L z - L 0
  have r : DifferentiableOn ℂ F (ball 0 (2*R)) := dl.sub_const _
  have sub : ball (0:ℂ) R ⊆ ball (0:ℂ) (2*R) := ball_subset_ball (by linarith)
  have e (z : ℂ) (hz : z ∈ ball (0:ℂ) (2*R)) : T z = Complex.exp (a + F z) := by
    unfold F
    rw [Complex.exp_add,Complex.exp_sub,h₀,← q z hz,mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
  refine ⟨F,r.mono sub,fun z hz => e z (sub hz),fun z hz =>
    shrink hR hB r (by simp [F]) ?_ hz⟩
  intro y hy
  have m := h y hy
  rw [e y hy,Complex.norm_exp,Complex.add_re,Complex.ofReal_re,← Real.exp_add,
    Real.exp_le_exp,add_le_add_iff_left] at m
  exact m

#print axioms logarithm

end ZeroFree

end YMCS.Level.PureGuard
