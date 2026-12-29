import LoopTimeChargeModes
/-!
# Self-adjointness of every unnormalized winding character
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

lemma symmetric_product (i : ℕ) {P Q : Polynomial ℂ}
    (x : IsSelfAdjoint (operator A i P)) (y : IsSelfAdjoint (operator A i Q)) :
    IsSelfAdjoint (operator A i (P*Q)) := by
  have b : operator A i (P*Q) = operator A i P * operator A i Q := map_mul _ _ _
  have r : operator A i Q * operator A i P = operator A i P * operator A i Q := by
    rw [← b,mul_comm P Q]
    exact (map_mul _ _ _).symm
  rw [b,isSelfAdjoint_iff,star_mul,x.star_eq,y.star_eq,r]

lemma mode_adjoint (i m : ℕ) :
    IsSelfAdjoint (operator A i (Chebyshev.U ℂ (m:ℤ))) := by
  have b : IsSelfAdjoint (operator A i (2 * X)) := by
    rw [← one_add_one_eq_two,add_mul,one_mul,operator,map_add,aeval_X]
    exact (A.adjoint i).add (A.adjoint i)
  induction m using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [operator]
    | 1 => simpa using b
    | n+2 =>
      rw [Nat.cast_succ,Chebyshev.U_add_one,show ((n+1:ℕ):ℤ)-1 = n by omega,
        operator,map_sub]
      exact (symmetric_product A i b (ih (n+1) (by omega))).sub (ih n (by omega))

end Charge

#print axioms Charge.symmetric_product
#print axioms Charge.mode_adjoint

end YMCS.Torus.WilsonLoop.Time
