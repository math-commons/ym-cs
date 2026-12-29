import LoopTimeAuxEmitCost
/-!
# Cofactor with complementary temporal transport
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

def backTransport (U : Field N) :=
  ∑ i, ∑ j, rawCofactor e x x p q s t U i j * (reverseSegment (line e U) x s t).val i j

theorem back_identity (U : Field N) :
    readOp (fun r => carrier x (line e U r)⁻¹)
      (fun r => coupledWeight (Plane.links e U r)) p s t (emitGate p x) (absorbGate q x) =
    (spinSign p * (2*sign s t)) * backTransport e x p q s t U := by
  simp only [carrier,coupledWeight,inv_inv,emitGate,absorbGate_sum]
  rw [factorized]
  simp only [show (fun _ : T n => (1:Mat Hub)) = 1 from rfl,read_reverse,backTransport]

end Aux
end Charge

#print axioms Charge.Aux.back_identity

end YMCS.Torus.WilsonLoop.Time
