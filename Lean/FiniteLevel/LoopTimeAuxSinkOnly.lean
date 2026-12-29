import LoopTimeAuxSourceOnly
/-!
# The two-endpoint connected response is the original cofactor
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

variable (B C W : T n → Mat I) (x y : X I) (s t : T n)

variable (even : Even (Fintype.card I)) (d : ∀ t, (W t).det=1)
    (unit : ∀ t, W t * (W t)ᴴ = 1) (h : ∀ t, (B t).PosSemidef)
include even d unit h

lemma sink_only : spinRead B C W x s t 1 (finishOp y) = readFree B C W := by
  let u := pulseAt t (bra y)
  have a : spinRead B C W x s t 1 (finishOp y) = lineTrace B C W 0 0 u := by
    rw [spinRead,readOp,lineTrace]
    simp only [Bridge.product,← spin_exit]
    simp [lastLeg,insertedStep,u,hit,tick,one_up,Matrix.mul_assoc]
  rw [a,← source_identity _ _ _ _ _ _ even d unit h,read_free B C W even d unit h]
  have z : blockDiagonal (fun _ : T n => (0 : Matrix (X I) Unit ℂ)) = 0 := blockDiagonal_zero
  simp only [sourceDet,markedCycle,V,Pi.zero_apply,z,Matrix.mul_zero,sub_zero,
    Matrix.zero_mul,add_zero]
  rfl

lemma paired :
    spinRead B C W x s t (startOp x - 1) (finishOp y - 1) =
      2*sign s t * (GaugeTime.raw B C W).adjugate (y,t) (x,s) := by
  rw [← cofactor_identity _ _ _ _ _ _ _ even d unit h,spin_both]
  unfold spinRead
  rw [read_delta]
  have a := sink_only B C W x y s t even d unit h
  have b := source_only B C W x s t even d unit h
  have c := spin_empty B C W x s t
  unfold spinRead at a b c
  rw [a,b,← c,sub_self,sub_zero]

end Aux
end Charge

#print axioms Charge.Aux.sink_only
#print axioms Charge.Aux.paired

end YMCS.Torus.WilsonLoop.Time
