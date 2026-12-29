import LoopTimeChargeAltered
/-!
# Finite analytic coefficients for the physical twisted determinant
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}

variable (e : (N 2).val = n+1)

variable (x : Base N)

open WilsonSlice

lemma spin_separated : Separated (spinTest e x) := by
  apply Cells.tr
  apply Cells.product
  intro t
  have y := (continuous_apply t).comp (frame_cont e)
  have u := (continuous_apply t).comp (stream_cont e)
  have b := (continuous_apply t).comp (source_cont e)
  exact (((Cells.constant (turn_continuous.comp (colour_continuous.comp (y.mul u)))).mul
    (Cells.spin _)).mul (Cells.constant
    (turn_continuous.comp (colour_continuous.comp y.inv)))).mul
      (Cells.constant (M_continuous.comp b))

lemma altered_zero (b : Sample N) : altered e x 0 b = b.1 := by
  rw [altered,pin_zero,twist_one]
  exact Plane.rebuild _ _

lemma spin_zero (b : Sample N) : spinTest e x 0 b = (dirac b.1).det := by
  simpa [angle,altered_zero] using spinTest_angle e x 0 b

end Charge

#print axioms Charge.spin_separated
#print axioms Charge.altered_zero
#print axioms Charge.spin_zero

end YMCS.Torus.WilsonLoop.Time
