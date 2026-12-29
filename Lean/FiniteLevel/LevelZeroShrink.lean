import LevelZeroMaps
/-!
# A one-sided estimate controls the whole logarithm on the half disk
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
theorem shrink (hR : 0 < R) (hB : 0 < B) (d : DifferentiableOn ℂ F (ball 0 (2*R)))
    (p : F 0 = 0) (small : ∀ z ∈ ball (0:ℂ) (2*R), (F z).re ≤ B)
    (hz : z ∈ ball (0:ℂ) R) : ‖F z‖ ≤ 2*B := by
  let g (x : ℂ) := F x / (2*B - F x)
  have g₀ : g 0 = 0 := by simp [g,p]
  have hd : DifferentiableOn ℂ g (ball 0 (2*R)) :=
    d.div ((differentiableOn_const _).sub d) (fun x hx => away hB (small x hx))
  have m : Set.MapsTo g (ball 0 (2*R)) (closedBall (g 0) 1) := by
    intro x hx
    rw [g₀,mem_closedBall,dist_zero_right]
    exact ratio hB (small x hx)
  have h : z ∈ ball (0:ℂ) (2*R) := ball_subset_ball (by linarith) hz
  have q := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd m h
  rw [g₀,dist_zero_right] at q
  have y : ‖g z‖ ≤ 1/2 := by
    refine q.trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mem_ball.mp hz]
  unfold g at y
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (away hB (small z h)))] at y
  have e := norm_sub_le (2*B:ℂ) (F z)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hB] at e
  norm_num at e
  linarith

#print axioms shrink

end ZeroFree

end YMCS.Level.PureGuard
