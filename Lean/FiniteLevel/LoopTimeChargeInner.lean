import LoopTimeChargeSymmetric
/-!
# Exact operator character fusion identities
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

lemma mode_pair (i m n : ℕ) :
    ⟪modeVector A i m,modeVector A i n⟫_ℂ =
      ⟪A.vacuum,vector A i (Chebyshev.U ℂ m * Chebyshev.U ℂ n)⟫_ℂ := by
  rw [vector_mul]
  have a : ContinuousLinearMap.adjoint (operator A i (Chebyshev.U ℂ m)) = _ :=
    (mode_adjoint A i m).star_eq
  rw [← ContinuousLinearMap.adjoint_inner_left,a]
  rfl

lemma mode_fusion (i m n : ℕ) :
    ⟪modeVector A i (m+1),modeVector A i (n+1)⟫_ℂ =
      ⟪modeVector A i m,modeVector A i n⟫_ℂ +
        ⟪A.vacuum,modeVector A i (m+n+2)⟫_ℂ := by
  have q := cheb_product (m+1) (n+1)
  rw [Nat.cast_succ,add_sub_cancel_right,add_sub_cancel_right,
    show (m:ℤ)+1+((n:ℤ)+1) = (↑(m+n+2:ℕ):ℤ) by omega] at q
  rw [mode_pair,mode_pair,Nat.cast_succ,Nat.cast_succ,sub_eq_iff_eq_add'.mp q,vector_add,
    inner_add_right]
  rfl

end Charge

#print axioms Charge.mode_pair
#print axioms Charge.mode_fusion

end YMCS.Torus.WilsonLoop.Time
