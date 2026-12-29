import LoopTimeAuxLine
/-!
# The transporter identity in original Wilson coordinates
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

def physicalFactor := (spinSign p * (2*sign s t)) * rowPhase q t

lemma physicalFactor_norm : ‖physicalFactor p q s t‖ = 1 := by
  rw [physicalFactor,norm_mul,phase_norm,rowPhase_norm,mul_one]

theorem physical_identity (U : Field N) :
    readOp (fun r => coupled x (line e U r)⁻¹)
      (fun r => coupledWeight (Plane.links e U r)) p s t (openGate p x) (closeGate q x) =
    physicalFactor p q s t * physicalTransport e x p q s t U := by
  rw [transport_identity,physical_transport,physicalFactor,mul_assoc _ (rowPhase q t),
    ← mul_assoc (rowPhase _ _),rowPhase_sq,one_mul]

lemma segment_same (v : T n → Line N) : segment v s s = v s := by
  have h (r : T n) : r ≤ s → follow 1 (tailLinks v s) r = 1 := by
    induction r using Fin.induction with
    | zero => intro; rfl
    | succ i ih =>
      intro a
      have d : i.castSucc < s := Fin.castSucc_lt_succ.trans_le a
      rw [follow_succ,ih d.le,tailLinks,if_neg d.not_ge,mul_one]
  rw [segment,if_pos le_rfl,through,h _ le_rfl,one_mul,tailLinks,if_pos le_rfl]

lemma physical_same (v : T n → Line N) :
    physicalLine v x true s s = 1 := by
  simp [physicalLine,segment_same]

end Aux
end Charge

#print axioms Charge.Aux.physicalFactor_norm
#print axioms Charge.Aux.physical_identity
#print axioms Charge.Aux.segment_same
#print axioms Charge.Aux.physical_same

end YMCS.Torus.WilsonLoop.Time
