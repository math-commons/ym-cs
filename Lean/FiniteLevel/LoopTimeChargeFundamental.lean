import LoopTimeChargeActual
/-!
# The unscreened fundamental at zero determinant level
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
open scoped NNReal InnerProductSpace
open Grid (Data)
open History
open Polynomial
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model S E)

lemma first_poly : wilsonPoly 1 = X := by
  rw [wilsonPoly,Nat.cast_one,Nat.cast_one,Chebyshev.U_one,← mul_assoc,← map_ofNat (C (R:=ℂ)) 2,
    ← map_mul,one_add_one_eq_two,inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),map_one,one_mul]

lemma first_vector (i : ℕ) : windVector A i 1 = A.M i A.vacuum := by
  rw [windVector,first_poly,vector,operator,aeval_X]

lemma Outcome.fundamental {k i : ℕ} (u : Outcome A i k) (l : k = 0) :
    A.M i A.vacuum ≠ 0 ∧ ∀ t, 0 < t → A.flow.T t (A.M i A.vacuum) = 0 := by
  rw [← first_vector]
  exact u.collapsed 1 (by omega)

lemma Outcome.higher {k i : ℕ} (u : Outcome A i k) {m : ℕ} (l : 2*k < m)
    (x : E) {t : ℝ≥0} (p : 0 < t) :
    ⟪windVector A i m,A.flow.T t x⟫_ℂ = 0 := by
  rw [← A.flow.symm,(u.collapsed m l).2 t p,inner_zero_left]

end Charge

#print axioms Charge.first_poly
#print axioms Charge.first_vector
#print axioms Charge.Outcome.fundamental
#print axioms Charge.Outcome.higher

end YMCS.Torus.WilsonLoop.Time
