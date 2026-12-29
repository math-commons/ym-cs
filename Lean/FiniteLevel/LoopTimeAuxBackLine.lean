import LoopTimeAuxBack
/-!
# Physical spin fields with the reverse Wilson line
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

variable (x y : Base N) (p q : Bool) (s t : T n)

def backLine (v : T n → Line N) (x : Base N) (q : Bool) (s t : T n) :=
  reverseSegment v x s t * (if q then (v t x)⁻¹ else 1)

def backPhysical (U : Field N) :=
  colorPair (backLine (line e U) x q s t)
    (actualCofactor e x x p q s (landing q t) U)

theorem back_physical (U : Field N) :
    backPhysical e x p q s t U = rowPhase q t * backTransport e x p q s t U := by
  cases q
  · simp only [backPhysical,backLine,landing,rowPhase,Bool.false_eq_true,if_false,mul_one]
    have a := funext fun i => funext (actual_lower e x x p s t U i)
    rw [a,colorPair_scale]
    rfl
  simp only [backPhysical,backLine,landing,rowPhase,if_true,one_mul]
  have a := funext fun i => funext (actual_upper e x x p s t U i)
  rw [a,colorPair_change,inv_mul_cancel_right]
  rfl

theorem reverse_identity (U : Field N) :
    readOp (fun r => carrier x (line e U r)⁻¹)
      (fun r => coupledWeight (Plane.links e U r)) p s t (emitGate p x) (absorbGate q x) =
    physicalFactor p q s t * backPhysical e x p q s t U := by
  rw [back_identity,back_physical,physicalFactor,mul_assoc _ (rowPhase q t),
    ← mul_assoc (rowPhase _ _),rowPhase_sq,one_mul]

end Aux
end Charge

#print axioms Charge.Aux.back_physical
#print axioms Charge.Aux.reverse_identity

end YMCS.Torus.WilsonLoop.Time
