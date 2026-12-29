import TiltIntegral
import TiltShift
set_option autoImplicit false
open Set Filter Metric
open scoped Topology Classical
noncomputable section
namespace YMCS.SignedCover
namespace TiltDisk
open Complex

variable {X : Type} [TopologicalSpace X] {S : Set X}
  {P Q : X → ℂ} {o : X} {u v ξ : ℂ} {ε c K : ℝ} {d : ℕ}
open MeasureTheory Gibbs
variable [MeasurableSpace X] [OpensMeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {f h : X → ℝ}

variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
  {σ : Measure Y} {G : Y → ℂ}
  {L H : ℂ → ℂ} {rep : X → Y}

variable {A B r : ℝ}


/-- Scale the two-constants estimate by the upper volume before paying
for the disk. -/
lemma averaged (win : Window ν S) (b : 0 < d) (z : Continuous rep)
    (p : LogDisk ν P H A) (q : LogDisk σ G L B)
    (a : Diagonal ν σ rep d G (K*Real.exp (-(8*r))))
    (m : ∀ w : ℝ, |w| ≤ 4 → ∀ x ∈ S,
      |(d:ℝ)*tilt w (P x) - tilt w (G (rep x))| ≤ 10*(K*Real.exp (-(8*r))))
    (scale : 4 ≤ r) (vol : 0 < K) (t : d*A + B ≤ K*Real.exp r) :
    ‖(d:ℂ)*H I - L I‖ ≤ K*Real.exp (-(2*r)) := by
  have x : 10*(K*Real.exp (-(8*r))) + K*Real.exp (-(8*r)) ≤ K*Real.exp (-(5*r)) := by
    rw [show -(5*r)=3*r + -(8*r) by ring, Real.exp_add]
    have u : 11 ≤ Real.exp (3*r) := by linarith [Real.add_one_le_exp (3*r)]
    linarith only [mul_le_mul_of_nonneg_right u
      (mul_nonneg vol.le (Real.exp_pos (-(8*r))).le)]
  have w (b : ℝ) : Real.exp (Real.log K + b) = K*Real.exp b := by
    rw [Real.exp_add,Real.exp_log vol]
  rw [← w,show Real.log K + -(2*r) = (Real.log K + -(5*r) + (Real.log K+r))/2 by ring]
  apply at_I (f := fun v => (d:ℂ)*H v - L v)
    ((p.diff.const_mul _).sub q.diff) (by linarith)
  · intro y e
    rw [w]
    exact (real_change win b z p q a m y e).trans x
  intro y e
  rw [w]
  refine (norm_sub_le ..).trans (le_trans (add_le_add ?_ (q.cap y e)) t)
  rw [norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (p.cap y e) (by positivity)

end TiltDisk
end YMCS.SignedCover
end
