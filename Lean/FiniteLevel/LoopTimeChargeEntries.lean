import LoopTimeChargeQuadratic
/-!
# Two entries under the elementary colour rotation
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

variable {q : ℂ} (h : q * conj q = 1)

lemma entry00 (t : ℝ) (U : SU) :
    (conjugate (turnBy h t) U).val 0 0 =
      quadratic t (U.val 0 0) (q*U.val 1 0 + conj q*U.val 0 1) (U.val 1 1) := by
  change (unitRotation q t * U.val * (unitRotation q t)ᴴ) 0 _ = _
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  simp [unitRotation,quadratic,-Complex.ofReal_cos,-Complex.ofReal_sin]
  linear_combination (Real.sin t:ℂ)^2 * U.val 1 1 * h

lemma entry01 (t : ℝ) (U : SU) :
    (conjugate (turnBy h t) U).val 0 1 =
      quadratic t (U.val 0 1) (q*(U.val 1 1-U.val 0 0)) (-(q^2)*U.val 1 0) := by
  change (unitRotation q t * U.val * (unitRotation q t)ᴴ) 0 _ = _
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  simp [unitRotation,quadratic,-Complex.ofReal_cos,-Complex.ofReal_sin]
  ring

end Charge

#print axioms Charge.entry00
#print axioms Charge.entry01

end YMCS.Torus.WilsonLoop.Time
