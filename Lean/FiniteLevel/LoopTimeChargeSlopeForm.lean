import LoopTimeChargeSlope
/-!
# The charge slope of the finite transfer and its analytic continuation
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

lemma Form.mean_derivative [DecidableEq I] {D : ℝ} (F : Form I D) (m n : ℕ) :
    (deriv (F.eval m n) 0).re =
      (n+1:ℝ) * (m*(F.eval m n 0).re + F.current n) :=
  slope_of_support (F.entire m n) (fun t => by rw [← mul_assoc]; exact F.tangent m n t)

lemma Admits.support {D : ℝ} {m n : ℕ} {f : ℝ → ℂ} {g : ℂ → ℂ}
    (a : Admits D m n f) (d : Differentiable ℂ g) (e : ∀ t, g (angle t) = f t)
    (t : ℝ) :
    (g 0).re + t * (deriv g 0).re ≤ (g t).re := by
  obtain ⟨I,i,c,F,h⟩ := a
  rw [along_angles d (F.entire m n) (fun t => (e t).trans (h t).symm),F.mean_derivative,
    ← mul_assoc]
  exact F.tangent m n t

end Charge

#print axioms Charge.Form.mean_derivative
#print axioms Charge.Admits.support

end YMCS.Torus.WilsonLoop.Time
