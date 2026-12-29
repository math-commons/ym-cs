import LoopStepCopies
import LoopTimePackets
/-!
# Jacobi action on character copies and compression of the first two powers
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

namespace Step
open Reference Vacuum.Forest

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
open Polynomial
open Charge Transfer
variable {S : Grid.Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {A : Model S E} {i : ℕ}

lemma first_character (A : Model S E) (i : ℕ) :
    modeOp A i 1 = A.M i + A.M i := by
  change operator A i (Chebyshev.U ℂ 1) = _
  rw [operator,Chebyshev.U_one,← one_add_one_eq_two,add_mul,one_mul,map_add,aeval_X]

lemma first_step (A : Model S E) (i : ℕ) (x : E) :
    A.M i x = (1/2:ℂ) • modeOp A i 1 x := by
  rw [first_character,_root_.add_apply,← two_smul ℂ,smul_smul]
  norm_num

lemma jacobi (A : Model S E) (i n : ℕ) (x : E) :
    A.M i (modeOp A i (n+1) x) =
    (1/2:ℂ) • (modeOp A i n x + modeOp A i (n+2) x) := by
  have a := op_fusion A i 0 n
  rw [op_zero,one_mul,Nat.zero_add n] at a
  rw [first_step,← mul_apply_eq_comp,a,_root_.add_apply]

namespace Haar

lemma norm_apply (u : Haar A i) (x : Transfer.support A.flow) :
    ‖A.M i x‖ = ‖x‖/2 := by
  rw [first_step,norm_smul,u.norm_mode,Complex.norm_div,norm_one,
    Complex.norm_ofNat]
  ring

lemma one (u : Haar A i) (x : Transfer.support A.flow) :
    Transfer.project A.flow (A.M i x) = 0 := by
  have z : Transfer.project A.flow (modeOp A i 1 x) = 0 := DFunLike.congr_fun (u 0) x
  rw [first_step,map_smul,z,smul_zero]

lemma two (u : Haar A i) (x : Transfer.support A.flow) :
    Transfer.project A.flow (A.M i (A.M i x)) = (1/4:ℂ) • x := by
  have z : Transfer.project A.flow (modeOp A i 2 x) = 0 := DFunLike.congr_fun (u 1) x
  rw [first_step A i x,map_smul,jacobi A i 0,op_zero,show (1:E →L[ℂ] E) (x:E)=(x:E) from rfl,
    map_smul,map_smul,map_add,project_self,z,add_zero,smul_smul]
  norm_num

theorem compression (u : Haar A i) :
    A.compressed [i] = 0 ∧
    A.compressed [i,i] = (1/4:ℂ) • (1 : Transfer.support A.flow →L[ℂ] Transfer.support A.flow) := by
  constructor
  · exact ContinuousLinearMap.ext (u.one ·)
  exact ContinuousLinearMap.ext (u.two ·)

end Haar

end Step

#print axioms Step.first_character
#print axioms Step.first_step
#print axioms Step.jacobi
#print axioms Step.Haar.norm_apply
#print axioms Step.Haar.one
#print axioms Step.Haar.two
#print axioms Step.Haar.compression

end YMCS.Torus.WilsonLoop.Time
