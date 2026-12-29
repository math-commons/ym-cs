import LoopTimeChargeGain
import CompactMean
/-!
# Complex half-trace on a plaquette meeting the twisted line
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

def half (U : SU) := U.val.trace.re / 2

def shiftedHalf (z : ℂ) (A : SU) :=
  (Complex.exp z * A.val 0 0 + Complex.exp (-z) * A.val 1 1) * ((2:ℂ)⁻¹)

lemma real_half (A : SU) : (half A : ℂ) = A.val.trace * ((2:ℂ)⁻¹) := by
  have e : A.val.trace.im = 0 := by
    rw [trace_fin_two,(quaternion A).1]
    simp
  simp [half,div_eq_mul_inv]
  exact Complex.ext rfl (by simpa using e.symm)

lemma shifted_angle (t : ℝ) (A : SU) :
    shiftedHalf (angle t) A = (half (pulse t*A) : ℂ) := by
  rw [real_half]
  change _ = (energy tone (angle t) * A.val).trace * _
  rw [energy,trace_fin_two,diagonal_mul,diagonal_mul]
  simp [tone,shiftedHalf]

lemma shifted_zero (A : SU) : shiftedHalf 0 A = (half A : ℂ) := by
  rw [real_half,trace_fin_two]
  simp [shiftedHalf]

lemma shifted_real (t : ℝ) (A : SU) : (shiftedHalf t A).re = Real.cosh t * half A := by
  rw [shiftedHalf,← Complex.ofReal_neg,← Complex.ofReal_exp,← Complex.ofReal_exp]
  simp [half,trace_fin_two,(quaternion A).1,Real.cosh_eq,div_eq_mul_inv,-Complex.ofReal_exp]
  ring

end Charge

#print axioms Charge.real_half
#print axioms Charge.shifted_angle
#print axioms Charge.shifted_zero
#print axioms Charge.shifted_real

end YMCS.Torus.WilsonLoop.Time
