import LoopTimeChargePolynomial
/-!
# The two-factor SU(2) character identity needed for the sharp diagonal floor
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

open Polynomial
lemma cheb_product (a : ℕ) (b : ℤ) :
    Chebyshev.U ℂ a * Chebyshev.U ℂ b -
      Chebyshev.U ℂ ((a:ℤ)-1) * Chebyshev.U ℂ (b-1) = Chebyshev.U ℂ (a+b) := by
  induction a generalizing b with
  | zero => simp
  | succ a ih =>
    rw [Nat.cast_succ,add_sub_cancel_right,show (a:ℤ)+1+b = a+(b+1) by ring,
      ← ih (b+1),Chebyshev.U_add_one _ (a:ℤ),Chebyshev.U_add_one _ b,add_sub_cancel_right]
    ring

lemma square_difference (m : ℕ) :
    Chebyshev.U ℂ ((m:ℤ)+1)^2 - Chebyshev.U ℂ m^2 =
      Chebyshev.U ℂ (↑(2*(m+1):ℕ)) := by
  have h := cheb_product (m+1) (m+1)
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at h
  rw [sq,sq]
  convert h using 2
  push_cast
  ring

end Charge

#print axioms Charge.cheb_product
#print axioms Charge.square_difference

end YMCS.Torus.WilsonLoop.Time
