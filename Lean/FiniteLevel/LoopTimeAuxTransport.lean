import LoopTimeAuxFactorized
/-!
# The invariant vertical open line is an explicit transported adjugate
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

def transport (U : Field N) :=
  ∑ i, ∑ j, rawCofactor e x x p q s t U i j * (segment (line e U) s t x).val i j

theorem transport_identity (U : Field N) :
    readOp (fun r => coupled x (line e U r)⁻¹)
      (fun r => coupledWeight (Plane.links e U r)) p s t (openGate p x) (closeGate q x) = (spinSign p * (2*sign s t)) * transport e x p q s t U := by
  simp only [coupled,coupledWeight,inv_inv,openGate,closeGate_sum]
  rw [factorized]
  simp only [show (fun _ : T n => (1:Mat Hub)) = 1 from rfl,read_dual,transport]

end Aux
end Charge

#print axioms Charge.Aux.transport_identity

end YMCS.Torus.WilsonLoop.Time
