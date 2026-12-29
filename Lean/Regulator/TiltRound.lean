import TiltPrice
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

/-- One-box log. On the real diameter use the actual real log. The
bound on the disk is a separate single-box input. -/
structure LogDisk (ν : Measure X) (P : X → ℂ) (H : ℂ → ℂ) (B : ℝ) : Prop where
  cont : Continuous P
  diff : DifferentiableOn ℂ H (closedBall 0 4)
  cap : ∀ z, ‖z‖ ≤ 4 → ‖H z‖ ≤ B
  real : ∀ r : ℝ, |r| ≤ 4 → H r = ↑(Real.log (part ν (along r P)))
  read : exp (H I) = ∫ x, exp (P x) ∂ν

/-- A real comparison on the independent upper copies. The lower
exponent in this comparison is the pullback of the upper exponent. -/
def Diagonal (ν : Measure X) (σ : Measure Y) (rep : X → Y) (d : ℕ)
    (G : Y → ℂ) (r : ℝ) :=
  ∀ w : ℝ, |w| ≤ 4 →
    |(d:ℝ)*Real.log (part ν (fun x => along w G (rep x) / d)) -
      Real.log (part σ (along w G))| ≤ r

variable {A B r : ℝ}

lemma real_change (win : Window ν S) (b : 0 < d) (z : Continuous rep)
    (p : LogDisk ν P H A) (q : LogDisk σ G L B) (a : Diagonal ν σ rep d G c)
    (m : ∀ w : ℝ, |w| ≤ 4 → ∀ x ∈ S,
      |(d:ℝ)*tilt w (P x) - tilt w (G (rep x))| ≤ ε) (w : ℝ) (e : |w| ≤ 4) :
    ‖(d:ℂ)*H w - L w‖ ≤ ε+c := by
  have t := scaled_price win (along_cont w p.cont) ((along_cont w q.cont).comp z) b (m w e)
  rw [p.real w e,q.real w e,← ofReal_natCast,← ofReal_mul,← ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  exact (abs_sub_le _ _ _).trans (add_le_add t (a w e))

lemma high_bound (win : Window ν S) (b : 0 < d) (z : Continuous rep)
    (p : LogDisk ν P H A) (q : LogDisk σ G L B)
    (a : Diagonal ν σ rep d G (Real.exp (-(8*r))))
    (m : ∀ w : ℝ, |w| ≤ 4 → ∀ x ∈ S,
      |(d:ℝ)*tilt w (P x) - tilt w (G (rep x))| ≤ 10 * Real.exp (-(8*r)))
    (scale : 4 ≤ r) (t : d*A + B ≤ Real.exp r) :
    ‖(d:ℂ)*H I - L I‖ ≤ Real.exp (-(2*r)) := by
  have x : 10 * Real.exp (-(8*r)) + Real.exp (-(8*r)) ≤ Real.exp (-(5*r)) := by
    rw [show -(5*r)=3*r + -(8*r) by ring, Real.exp_add]
    have u : 11 ≤ Real.exp (3*r) := by linarith [Real.add_one_le_exp (3*r)]
    linarith only [mul_le_mul_of_nonneg_right u (Real.exp_pos (-(8*r))).le]
  rw [show -(2*r) = (-(5*r)+r)/2 by ring]
  apply at_I (f := fun v => (d:ℂ)*H v - L v)
    ((p.diff.const_mul _).sub q.diff) (by linarith)
    (fun w e => (real_change win b z p q a m w e).trans x)
  intro w e
  refine (norm_sub_le ..).trans (le_trans (add_le_add ?_ (q.cap w e)) t)
  rw [norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (p.cap w e) (by positivity)

end TiltDisk
end YMCS.SignedCover
end
