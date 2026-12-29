import LoopTimeAuxSwapOrder
/-!
# The reverse transporter includes an exact empty path at neighboring dates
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

variable (v : T n → Line N) (x : Base N) (s t : T n) (p : Bool) (i j : Color)

def reverseSegment :=
  if s=finRotate _ t then (1:SU)
  else (segment v (finRotate _ t) ((finRotate _).symm s) x)⁻¹

lemma wire_empty :
    readOp (fun r => wire x (v r)⁻¹) 1 p (finRotate _ t) t (release i) (ignite j) =
      (1:SU).val i j := by
  have d (r : T n) :
      release i * ignite j * wire x (v r)⁻¹ = release i * ignite j := by
    rw [Matrix.mul_assoc,wire_idle]
  rw [adjacent,Bridge.product,hit_since _ _ _ _ d,if_pos (Fin.le_last _),
    ordinary_tail,wire_product,← Matrix.mul_assoc,wire_out]
  simpa only [inv_one,wire_one,Matrix.one_mul,Pi.one_apply] using
    wire_entry x j i 1

lemma read_reverse :
    readOp (fun r => wire x (v r)⁻¹) 1 p s t (release i) (ignite j) =
      (reverseSegment v x s t).val i j := by
  by_cases e : s=finRotate _ t
  · subst s
    rw [wire_empty,reverseSegment,if_pos rfl]
  rw [swap_order _ _ _ _ _ _ e,wire_read,reverseSegment,if_neg e]

end Aux
end Charge

#print axioms Charge.Aux.wire_empty
#print axioms Charge.Aux.read_reverse

end YMCS.Torus.WilsonLoop.Time
