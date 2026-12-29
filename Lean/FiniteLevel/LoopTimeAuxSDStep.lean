import LoopTimeAuxSDLocal
/-!
# Temporal projection onto the forward and backward fermion shifts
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

lemma lower_hop (U : Field N) (z w : Site N) (i j : Color) (a : Torus.Spin) :
    stepOp 2 U (z,i,1) (w,j,a) = if a=1 then Torus.shift U 2 z w i j else 0 := by
  fin_cases a <;> norm_num [stepOp,Torus.hop,gamma,Matrix.one_apply]

lemma upper_hop (U : Field N) (z w : Site N) (i j : Color) (a : Torus.Spin) :
    stepOp 2 U (z,i,0) (w,j,a) = if a=0 then star (Torus.shift U 2 w z j i) else 0 := by
  fin_cases a <;> norm_num [stepOp,Torus.hop,gamma,Matrix.one_apply]

lemma lower_trace (U : Field N) (z : Site N) (i : Color) :
    (stepOp 2 U * (dirac U).adjugate) (z,i,1) (z,i,1) =
    Torus.seam z 2 * ∑ j, (dirac U).adjugate (Torus.step z 2,j,1) (z,i,1) * (U (z,2)).val i j := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,lower_hop,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
  rw [Finset.sum_eq_single_of_mem (Torus.step z 2) (mem_univ _)]
  · simp only [Torus.shift,if_true,mul_assoc,mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  intro w _ h
  simp [Torus.shift,h.symm]

end Aux
end Charge

#print axioms Charge.Aux.lower_hop
#print axioms Charge.Aux.upper_hop
#print axioms Charge.Aux.lower_trace

end YMCS.Torus.WilsonLoop.Time
