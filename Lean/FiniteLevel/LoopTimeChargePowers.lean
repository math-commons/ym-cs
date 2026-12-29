import LoopTimeChargeUnitary
/-!
# Winding character differences are the real powers of a unitary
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

lemma op_step (i n : ℕ) :
    modeOp A i (n+2) = (A.M i + A.M i) * modeOp A i (n+1) - modeOp A i n := by
  unfold modeOp operator
  rw [Nat.cast_succ,Chebyshev.U_add_one,show ((n+1:ℕ):ℤ)-1 = n by omega,
    map_sub,map_mul,← one_add_one_eq_two,add_mul,one_mul,map_add,aeval_X]

variable {i : ℕ} {R D : E →L[ℂ] E}

lemma split_power (b : R + D = A.M i + A.M i) (c : R * D = 1) (n : ℕ) :
    modeOp A i (n+1) = R^(n+1) + D * modeOp A i n := by
  induction n with
  | zero =>
    rw [op_zero,mul_one,pow_one,b]
    change operator A i (Chebyshev.U ℂ 1) = _
    rw [operator,Chebyshev.U_one,← one_add_one_eq_two,add_mul,one_mul,map_add,aeval_X]
  | succ n ih =>
    rw [op_step,← b,add_mul,ih,mul_add R,← mul_assoc R D,c,one_mul,pow_succ' R (n+1)]
    abel

lemma mode_powers (b : R + star R = A.M i + A.M i)
    (h : R ∈ unitary (E →L[ℂ] E)) (n : ℕ) :
    modeOp A i (n+2) - modeOp A i n = R^(n+2) + star (R^(n+2)) := by
  rw [split_power A b h.2 (n+1),split_power A ((add_comm _ _).trans b) h.1 n,mul_add,
    ← mul_assoc (star R) R,h.1,one_mul,star_pow,← pow_succ' (star R)]
  abel

end Charge

#print axioms Charge.op_step
#print axioms Charge.split_power
#print axioms Charge.mode_powers

end YMCS.Torus.WilsonLoop.Time
