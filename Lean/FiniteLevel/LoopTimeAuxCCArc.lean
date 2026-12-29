import LoopTimeAuxCCDirac
/-!
# Exact charge conjugation for any transported fermion arc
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

def arcPair (U : Field N) (z w : Site N) (p : Torus.Spin) (Q : SU) :=
  colorPair Q (fun i j => (dirac U).adjugate (w,j,p) (z,i,p))

lemma arc_entry (U : Field N) (z w : Site N) (p : Torus.Spin) (Q : SU) (i j : Color) :
    (dirac U).adjugate (w,j,p) (z,i,p) * Q.val i j =
      (dirac U).adjugate (z,flip i,flip p) (w,flip j,flip p) *
      (Q⁻¹).val (flip j) (flip i) := by
  rw [cofactor_dual U (w,j,p) (z,i,p),color_signed Q i j]
  have q : charge (w,j,p) * charge (z,i,p) = parity i * parity j := by
    rw [charge,charge,mul_mul_mul_comm,paritySq,mul_one,mul_comm]
  rw [q,mul_mul_mul_comm,← q, mul_mul_mul_comm _ _ (charge (w,j,p)),chargeSq,chargeSq,
    one_mul,one_mul]
  rfl

theorem arc_reverse (U : Field N) (z w : Site N) (p : Torus.Spin) (Q : SU) :
    arcPair U z w p Q = arcPair U w z (flip p) Q⁻¹ := by
  unfold arcPair colorPair
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv flip _ _ fun j => ?_
  exact Fintype.sum_equiv flip _ _ fun i => arc_entry U z w p Q i j

end Aux
end Charge

#print axioms Charge.Aux.arc_entry
#print axioms Charge.Aux.arc_reverse

end YMCS.Torus.WilsonLoop.Time
