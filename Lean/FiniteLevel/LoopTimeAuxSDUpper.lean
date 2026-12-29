import LoopTimeAuxSDStep
/-!
# The backward hop and its signed seam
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

namespace Aux
open YMCS.TimeCycle
variable [DecidableEq I] [DecidableEq J] {n : ℕ}

open Plane YMCS.TimeCycle
open scoped Kronecker
variable {n : ℕ}

lemma upper_trace (U : Field N) (z : Site N) (i : Color) :
    (stepOp 2 U * (dirac U).adjugate) (Torus.step z 2,i,0) (Torus.step z 2,i,0) =
    star (Torus.seam z 2) * ∑ j,
      (dirac U).adjugate (z,j,0) (Torus.step z 2,i,0) * ((U (z,2))⁻¹).val i j := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,upper_hop,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
  rw [Finset.sum_eq_single_of_mem z (mem_univ _)]
  · simp only [Torus.shift,if_true,star_mul,mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change star ((U (z,2)).val j i) * star (Torus.seam z 2) * _ =
      _ * (_ * star ((U (z,2)).val j i))
    ring
  intro w _ h
  have y : Torus.step w 2 ≠ Torus.step z 2 := fun e => h (add_right_cancel e)
  simp [Torus.shift,y]

end Aux
end Charge

#print axioms Charge.Aux.upper_trace

end YMCS.Torus.WilsonLoop.Time
