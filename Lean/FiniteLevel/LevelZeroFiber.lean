import LevelZeroPrice
/-!
# A real price and a zero-free tilt suffice on the physical fiber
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
open ProbabilityTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {g φ : X → ℝ}
structure RealPrice (μ : Measure X) (g φ : X → ℝ) (R B : ℝ) : Prop where
  pos : 0 < B
  finite : Integrable (moment g φ (2*R)) μ
  cost : (∫ x, moment g φ (2*R) x ∂μ) ≤ (∫ x, g x ∂μ) * exp B

theorem RealPrice.fiber (p : RealPrice μ g φ R B) (hR : 0 < R)
    (hw : AEMeasurable g μ) (nn : ∀ x, 0 ≤ g x) (hm : AEMeasurable φ μ)
    (nz : ∀ z ∈ ball (0:ℂ) (2*R), Contour.tilt μ g φ z ≠ 0) :
    ∃ F, DifferentiableOn ℂ F (ball 0 R) ∧
      (∀ z ∈ ball (0:ℂ) R, Contour.tilt μ g φ z =
        Complex.exp (↑(Real.log (∫ x, g x ∂μ)) + F z)) ∧
      ∀ z ∈ ball (0:ℂ) R, ‖F z‖ ≤ 2*B := by
  have o := tilt_origin nn (nz 0 (mem_ball_self (by positivity)))
  refine logarithm hR p.pos (tilt_diff hw nn hm nz) nz o.2 ?_
  intro z hz
  rw [Real.exp_log o.1]
  exact (tilt_upper nn p.finite hz).trans p.cost

theorem RealPrice.loss (p : RealPrice μ g φ R B) (hR : 1 < R)
    (hw : AEMeasurable g μ) (nn : ∀ x, 0 ≤ g x) (hm : AEMeasurable φ μ)
    (nz : ∀ z ∈ ball (0:ℂ) (2*R), Contour.tilt μ g φ z ≠ 0) :
    (∫ x, g x ∂μ) ≤ ‖Contour.tilt μ g φ Complex.I‖ * exp (4*B*(1/R)^2) := by
  obtain ⟨F,d,q,b⟩ := p.fiber (zero_lt_one.trans hR) hw nn hm nz
  rw [show 4*B = 2*(2*B) by ring]
  apply Contour.phase_loss μ g φ (Real.log (∫ x, g x ∂μ)) 0 hR d b
  simpa only [Complex.ofReal_zero,mul_zero,add_zero] using q

#print axioms RealPrice.fiber
#print axioms RealPrice.loss

end ZeroFree

end YMCS.Level.PureGuard
