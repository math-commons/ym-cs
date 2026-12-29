import LoopStepThermalCaps
/-!
# Thermal cut failures with exponentially bounded marked data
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


theorem pay (v : i ≤ n) : exp (-3*C*a i) * D.T i ≤
    2 * exp (-C*a i) * ‖D.original‖ := by
  apply (mul_le_mul_of_nonneg_left (w.variation v) (exp_pos _).le).trans
  rw [← mul_assoc, mul_left_comm (exp _) 2 _, ← exp_add]
  rw [show -3*C*a i + 2*C*a i = -C*a i by ring]

theorem first :
    exp (C*a 0) * (exp (-4*C*a 0) * D.T 0) ≤ 2 * exp (-C*a 0) * ‖D.original‖ := by
  rw [← mul_assoc,← exp_add,show C*a 0 + -4*C*a 0 = -3*C*a 0 by ring]
  exact w.pay (Nat.zero_le _)

theorem cost (v : i < n) :
    exp (C*a i) * (D.h i * D.M i) ≤ 2 * exp (-C*a i) * ‖D.original‖ := by
  have y := (w.good v.le).cap
  change D.M i ≤ exp (4*C*a i) * D.T i at y
  refine le_trans ?_ (w.pay v.le)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (w.peak i v).2 y
    (w.m i v.le) (exp_pos _).le) (exp_pos _).le).trans
  rw [← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add,
    show C*a i + -8*C*a i + 4*C*a i = -3*C*a i by ring]

theorem speed (v : i < n) :
    2 * exp (-C*a i) ≤ exp (-C*a (i+1)) := by
  have g := mul_le_mul_of_nonneg_left (w.cool i v) (zero_le_one.trans w.one)
  have o : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
  apply (mul_le_mul_of_nonneg_right o (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [g,w.margins.size (i:=i+1) v]

end Witness
end Thermal

end Step

#print axioms Step.Thermal.Witness.pay
#print axioms Step.Thermal.Witness.first
#print axioms Step.Thermal.Witness.cost
#print axioms Step.Thermal.Witness.speed

end YMCS.Torus.WilsonLoop.Time
