import LoopTimeChargeCurrent
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
/-!
# The derivative fixed by a real supporting line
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

lemma slope_of_support {F : ℂ → ℂ} (u : Differentiable ℂ F) {D : ℝ}
    (p : ∀ t : ℝ, (F 0).re + t*D ≤ (F t).re) :
    (deriv F 0).re = D := by
  have h : HasDerivAt F (deriv F 0) ((0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]; exact (u 0).hasDerivAt
  have a := h.real_of_complex.sub ((hasDerivAt_id' (0:ℝ)).mul_const D)
  have b : IsLocalMin (fun t : ℝ => (F t).re - t*D) 0 := by
    refine Eventually.of_forall fun t => ?_
    change (F ((0:ℝ):ℂ)).re - 0*D ≤ _
    rw [Complex.ofReal_zero,zero_mul,sub_zero]
    exact le_sub_iff_add_le.mpr (p t)
  have y := a.deriv.symm.trans b.deriv_eq_zero
  rw [one_mul,sub_eq_zero] at y
  exact y

theorem support_lines {F : ℂ → ℂ} (u : Differentiable ℂ F) {D : ℝ}
    (p : ∀ t : ℝ, (F 0).re + t*D ≤ (F t).re) (t : ℝ) :
    (F 0).re + t*(deriv F 0).re ≤ (F t).re := by
  rw [slope_of_support u p]
  exact p t

end Charge

#print axioms Charge.slope_of_support
#print axioms Charge.support_lines

end YMCS.Torus.WilsonLoop.Time
