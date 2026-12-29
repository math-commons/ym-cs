import LoopTimeAuxSpinRead
/-!
# One source alone leaves the thermal trace unchanged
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

lemma source_only : spinRead B C W x s t (startOp x) 1 = readFree B C W := by
  let v := pulseAt s (leftAt x (W s))
  let w := pulseAt s (rightAt x)
  have a : spinRead B C W x s t (startOp x) 1 = lineTrace B C W v w 0 := by
    rw [spinRead,readOp,lineTrace]
    simp only [Bridge.product,← spin_entry]
    have y (r : T n) :
        insertedStep (B r) (C r) (W r) (v r) (w r) 0 =
        spinLink (W r) * firstLeg x s r * sheet (B r) (C r) * secondLeg x s r := by
      rw [insertedStep,neg_zero,one_down,Matrix.one_mul]
      by_cases u : r=s
      · subst r
        simp only [v,w,firstLeg,secondLeg,pulseAt,if_true,slide_left]
      simp [v,w,firstLeg,secondLeg,pulseAt,u,one_up]
    simp [hit,y]
  rw [a,← source_identity _ _ _ _ _ _ even d unit h,read_free B C W even d unit h]
  have z : blockDiagonal (0 : T n → Matrix Unit (X I) ℂ) = 0 := blockDiagonal_zero
  simp only [sourceDet,markedCycle,z,Matrix.mul_zero,add_zero]
  rfl

end Aux
end Charge

#print axioms Charge.Aux.source_only

end YMCS.Torus.WilsonLoop.Time
