import LoopTimeChargeFusion
/-!
# Full Wilson character and its square increment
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

def full (m : ℕ) (A : SU) := ((m:ℂ)+1) * character m A

lemma char_step (m : ℕ) (A : SU) :
    full (m+1) A ^ 2 - full m A ^ 2 = full (2*(m+1)) A := by
  have y := congrArg (Polynomial.eval (A.val.trace/2)) (square_difference m)
  rw [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_pow,
    ← Nat.cast_succ,chebyshev,chebyshev,chebyshev] at y
  exact y

lemma full_real (m : ℕ) (A : SU) : conj (full m A) = full m A := by
  simp only [full,map_mul,map_add,map_natCast,map_one,char_real]

end Charge

#print axioms Charge.char_step
#print axioms Charge.full_real

end YMCS.Torus.WilsonLoop.Time
