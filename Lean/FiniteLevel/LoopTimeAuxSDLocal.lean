import LoopTimeAuxNearestBound
/-!
# The exact local Dirac equation before normalized integration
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

def stepOp (i : Axis) (U : Field N) : Mat (State N) := Matrix.of (Torus.hop U i)

def diagBlock (z : Site N) (A : Mat (State N)) : ℂ :=
  ∑ c : Color, ∑ j : Torus.Spin, A (z,c,j) (z,c,j)

def scalarAt (z : Site N) (U : Field N) := diagBlock z (dirac U).adjugate

def axialAt (z : Site N) (i : Axis) (U : Field N) :=
  diagBlock z (stepOp i U * (dirac U).adjugate)

lemma row_equation (a : State N) (U : Field N) :
    2 * (dirac U).adjugate a a -
      ∑ i, (stepOp i U * (dirac U).adjugate) a a = (dirac U).det := by
  have h := congrArg (fun A => A a a) (Matrix.mul_adjugate (dirac U))
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one,Matrix.mul_apply,
    dirac,of_apply,sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq,
    mem_univ,if_true,Finset.sum_mul] at h
  rw [Finset.sum_comm (f:=fun b i => Torus.hop U i a b * _)] at h
  exact h

lemma local_equation (z : Site N) (U : Field N) :
    2 * scalarAt z U - ∑ i, axialAt z i U = 4 * (dirac U).det := by
  have q := Finset.sum_congr (s₁:=univ) rfl (fun c _ =>
    Finset.sum_congr (s₁:=univ) rfl (fun j _ => row_equation (z,c,j) U))
  simp only [Fin.sum_univ_two] at q
  simp only [scalarAt,diagBlock,axialAt,Fin.sum_univ_two,Finset.sum_add_distrib]
  linear_combination q

end Aux
end Charge

#print axioms Charge.Aux.row_equation
#print axioms Charge.Aux.local_equation

end YMCS.Torus.WilsonLoop.Time
