import LoopTimeAuxCCMove
/-!
# A single temporal hopping expectation is site independent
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

open Torus.Rigid WilsonFree

def oneHop (z : Site N) (U : Field N) :=
  ∑ i : Color, (stepOp 2 U * (dirac U).adjugate) (z,i,1) (z,i,1)

lemma hop_sum (v : Site N) (r : Axis) (U : Field N) (a : State N) :
    (stepOp r (Rigid.slide v U) * (dirac (Rigid.slide v U)).adjugate) a a =
    (stepOp r U * (dirac U).adjugate) (Rigid.lift v a) (Rigid.lift v a) := by
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine Fintype.sum_equiv (Rigid.lift v) _ _ fun j => ?_
  rw [stepOp,stepOp,Matrix.of_apply,Matrix.of_apply,hop_turn,slide_adjugate]
  have d (A B C D : ℂ) (h : A*A=1) (q : C*C=1) : A*B*C*(C*D*A)= B*D := by
    linear_combination B * D * C^2 * h + B * D * q
  exact d _ _ _ _ (phase_sq _ _) (phase_sq _ _)

lemma one_hop_cont (z : Site N) : Continuous (oneHop z) := by
  have c : Continuous (stepOp (N:=N) 2) := by
    apply continuous_matrix
    intro a b
    exact (continuous_const.mul (shift_continuous _ _ _ _ _)).add
      (continuous_const.mul (shift_continuous _ _ _ _ _).star)
  unfold oneHop
  refine continuous_finsetSum _ fun i _ => ?_
  exact (c.matrix_mul dirac_continuous.matrix_adjugate).matrix_elem (z,i,1) (z,i,1)

lemma site_independent (β : ℝ) (k : ℕ) (z : Site N) :
    plain β k (oneHop (0:Site N)) = plain β k (oneHop z) := by
  rw [plain_slide z β k (one_hop_cont 0)]
  simp only [oneHop,hop_sum,Rigid.lift,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,
    addr,Equiv.coe_addRight,zero_add]
  rfl

end Aux
end Charge

#print axioms Charge.Aux.hop_sum
#print axioms Charge.Aux.one_hop_cont
#print axioms Charge.Aux.site_independent

end YMCS.Torus.WilsonLoop.Time
