import LoopTimeAuxReadOp
/-!
# Bilinear paired response in the two physical spin conventions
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

def upper : X I → Bool
  | .inl _ => true
  | .inr _ => false

def startOp (x : X I) := exterior (upShear (if upper x then -ket x else ket x))
def finishOp (y : X I) := exterior (downShear (-(bra y)))

def spinRead (V H : Mat (Many I)) :=
  readOp (fun r => spinLink (W r)) (fun r => sheet (B r) (C r)) (upper x) s t V H

lemma spin_entry (r : T n) :
    spinLink (W r) * firstLeg x s r * sheet (B r) (C r) * secondLeg x s r =
      tick (upper x) (spinLink (W r)) (sheet (B r) (C r)) (hit s (startOp x) r) := by
  cases x <;> by_cases h : r=s <;>
    simp [upper,firstLeg,secondLeg,startOp,tick,hit,pulseAt,h,lead,rightAt,one_up]

lemma spin_exit (r : T n) : lastLeg y t r = hit t (finishOp y) r := by
  by_cases h : r = t <;> simp [lastLeg,finishOp,hit,pulseAt,h,one_down]

lemma spin_both : readCofactor B C W x y s t = spinRead B C W x s t (startOp x) (finishOp y) := by
  rw [trace_marked,traceOp,spinRead,readOp]
  simp only [Bridge.product,← spin_entry,← spin_exit,Matrix.mul_assoc]

lemma spin_empty : readFree B C W = spinRead B C W x s t 1 1 := by
  rw [trace_free,traceOp,spinRead,readOp]
  simp [Bridge.product,hit,tick]

end Aux
end Charge

#print axioms Charge.Aux.spin_entry
#print axioms Charge.Aux.spin_exit
#print axioms Charge.Aux.spin_both
#print axioms Charge.Aux.spin_empty

end YMCS.Torus.WilsonLoop.Time
