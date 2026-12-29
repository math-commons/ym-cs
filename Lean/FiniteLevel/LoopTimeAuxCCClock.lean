import LoopTimeAuxCCReversed
/-!
# Temporal path translation by the complementary offset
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

variable (e : (N 2).val = n+1)

open Torus.Rigid

lemma clock_cast (a : ℕ) : Plane.clock e (cyc n a) = (a : ZMod (N 2).val) := by
  apply ZMod.val_injective
  rw [Plane.clock_val,ZMod.val_natCast,cyc_val,e]

def timeShift (a : ℕ) := Plane.point e (0,cyc n a)

lemma translated (x : Base N) (b a : ℕ) :
    addr (timeShift e b) (Plane.point e (x,cyc n a)) =
    Plane.point e (x,cyc n (b+a)) := by
  funext i
  fin_cases i <;> simp [addr,timeShift,Plane.point,Plane.join,clock_cast,add_comm]

lemma shifted_path (U : Field N) (a b : ℕ) :
    pathFrom (line e (Rigid.slide (timeShift e b) U)) 0 a =
      pathFrom (line e U) b a := by
  apply path_congr
  intro j _
  funext x
  simp only [zero_add,Plane.line,Rigid.slide,translated]

lemma to_origin (x : Base N) (a : ℕ) (h : a ≤ n+1) :
    addr (timeShift e (n+1-a)) (Plane.point e (x,cyc n a)) = Plane.point e (x,0) := by
  rw [translated,Nat.sub_add_cancel h]
  have z : cyc n (n+1) = 0 := Fin.ext (by simp [cyc_val])
  rw [z]

lemma from_origin (x : Base N) (b : ℕ) :
    addr (timeShift e b) (Plane.point e (x,0)) = Plane.point e (x,cyc n b) := by
  have z : cyc n 0 = 0 := Fin.ext (by simp [cyc_val])
  simpa only [z,add_zero] using translated e x b 0

end Aux
end Charge

#print axioms Charge.Aux.clock_cast
#print axioms Charge.Aux.translated
#print axioms Charge.Aux.shifted_path
#print axioms Charge.Aux.to_origin
#print axioms Charge.Aux.from_origin

end YMCS.Torus.WilsonLoop.Time
