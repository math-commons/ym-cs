import LoopStepThermalStop
/-!
# A geometric marked growth allowance of arbitrary fixed order
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Thermal
open YMCS.Marked.FiniteLevel.Depth YMCS.Contour Real
variable {D : YMCS.Marked.FiniteLevel.Depth.Data} {n i j : ℕ} {a : ℕ → ℝ} {C : ℝ}

namespace Witness

variable (w : Witness D n a C)
include w


theorem arithmetic (v : j ≤ n) (u : i ≤ j) :
    ((j-i:ℕ)+1:ℝ) * a j ≤ a i := by
  induction j, u using Nat.le_induction with
  | base => simp
  | succ t d ih =>
    have m : (1:ℝ) ≤ ((t-i:ℕ)+1:ℝ) := by simp
    have y := mul_le_mul_of_nonneg_left (w.cool t v) (zero_le_one.trans m)
    have z := mul_le_mul_of_nonneg_right m
      (show 0 ≤ a (t+1) by linarith only [w.large (t+1) v])
    rw [show t+1-i = t-i+1 by omega]
    push_cast
    linarith only [y,z,ih (by omega)]

theorem allowance {L R : ℝ} (v : j ≤ n) (u : i ≤ j)
    (b : L ≤ C*a j) (f : R ≤ C*a j) :
    exp L * exp (R * (j-i:ℕ)) ≤ exp (C*a i) := by
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (w.arithmetic v u) (zero_le_one.trans w.one),b,
    mul_le_mul_of_nonneg_right f (Nat.cast_nonneg (α:=ℝ) (j-i))]

/-- The growth order R is arbitrary, once the stop j is chosen sufficiently
far into the ultraviolet. No smallness of R versus the bare perimeter exponent
is needed for the error from excluded fields. -/
theorem marked {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] {F : ℕ → G} {F₀ : G}
    {L R : ℝ} (v : j ≤ n) (b : L ≤ C*a j) (f : R ≤ C*a j)
    (start : ‖F₀ - F 0‖ ≤
      exp L * exp (R * (j:ℝ)) * (exp (-4*C*a 0) * D.T 0))
    (between : ∀ i, i < j → ‖F i - F (i+1)‖ ≤
      exp L * exp (R * (j-i:ℕ)) * (D.h i * D.M i)) :
    ‖D.original⁻¹ • F₀ - D.original⁻¹ • F j‖ ≤ 2 * exp (-C*a j) := by
  refine w.normalized v (start.trans ?_) (fun i q => (between i q).trans ?_)
  · have e := w.allowance v (Nat.zero_le _) b f
    rw [Nat.sub_zero] at e
    exact mul_le_mul_of_nonneg_right e (mul_nonneg (exp_pos _).le (w.t 0 (by omega)))
  · exact mul_le_mul_of_nonneg_right (w.allowance v q.le b f)
      (mul_nonneg (w.peak i (by omega)).1 (w.m i (by omega)))

end Witness
end Thermal

end Step

#print axioms Step.Thermal.Witness.arithmetic
#print axioms Step.Thermal.Witness.allowance
#print axioms Step.Thermal.Witness.marked

end YMCS.Torus.WilsonLoop.Time
