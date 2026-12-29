import LoopTimeChargeChebyshev
/-!
# Normalized real Wilson polynomial for every positive integer charge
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

def wilsonPoly (m : ℕ) : Polynomial ℂ :=
  Polynomial.C (((m:ℂ)+1)⁻¹) * Polynomial.Chebyshev.U ℂ (m:ℤ)

lemma poly_eval (m : ℕ) (A : SU) :
    (wilsonPoly m).eval (A.val.trace/2) = character m A := by
  have h : (m:ℂ)+1 ≠ 0 := by exact_mod_cast (show m+1 ≠ 0 by omega)
  rw [wilsonPoly,Polynomial.eval_mul,Polynomial.eval_C,chebyshev,inv_mul_cancel_left₀ h]

lemma char_real (m : ℕ) (A : SU) : conj (character m A) = character m A := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [char_zero]
    | succ m =>
      have t : conj A.val.trace = A.val.trace := real_trace A
      have q : (m:ℂ)+2 ≠ 0 := by exact_mod_cast (show m+2 ≠ 0 by omega)
      have y := congrArg (starRingEnd ℂ) (recurrence m A)
      simp only [map_mul,map_add,map_sub,map_one,map_natCast,map_ofNat,t,ih m (by omega),
        ih (m-1) (by omega)] at y
      exact mul_left_cancel₀ q (y.trans (recurrence m A).symm)

end Charge

#print axioms Charge.poly_eval
#print axioms Charge.char_real

end YMCS.Torus.WilsonLoop.Time
