import LoopTimeChargeCompressed
/-!
# Exact adjacent determinant identity for character operators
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

open Transfer
def modeOp (i m : ℕ) := operator A i (Chebyshev.U ℂ (m:ℤ))

lemma op_fusion (i m n : ℕ) :
    modeOp A i (m+1) * modeOp A i (n+1) =
      modeOp A i m * modeOp A i n + modeOp A i (m+n+2) := by
  have q := cheb_product (m+1) (n+1)
  rw [Nat.cast_succ,add_sub_cancel_right,add_sub_cancel_right,
    show (m:ℤ)+1+((n:ℤ)+1) = (↑(m+n+2:ℕ):ℤ) by omega] at q
  simp only [modeOp,operator,Nat.cast_succ,← map_mul,sub_eq_iff_eq_add'.mp q,map_add]

lemma op_zero (i : ℕ) : modeOp A i 0 = 1 := by simp [modeOp,operator]

lemma op_determinant (i n : ℕ) :
    modeOp A i (n+1) * modeOp A i (n+1) - modeOp A i n * modeOp A i (n+2) = 1 := by
  induction n with
  | zero => rw [op_fusion,op_zero,one_mul,one_mul,show 0+0+2 = 2 by rfl,add_sub_cancel_right]
  | succ n ih =>
    rw [op_fusion,op_fusion A i n (n+2),show n+(n+2)+2 = n+1+(n+1)+2 by omega,add_sub_add_right_eq_sub]
    exact ih

end Charge

#print axioms Charge.op_fusion
#print axioms Charge.op_zero
#print axioms Charge.op_determinant

end YMCS.Torus.WilsonLoop.Time
