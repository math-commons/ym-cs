import LoopTimeAuxSegment
/-!
# Both cyclic orderings give the open parallel transport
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

lemma read_dual (v : T n → Line N) (x : Base N) (s t : T n) (p : Bool) (i j : Color) :
    readOp (fun r => dualWire x (v r)⁻¹) 1 p s t (ignite i) (release j) =
      (segment v s t x).val i j := by
  by_cases l : s ≤ t
  · rw [unwrapped _ _ _ _ _ _ (fun r => idle_in _ _ _) (fun r => idle_out _ _ _) l,
      dual_tail,dual_product,segment,if_pos l,through,dual_entry]
  rw [wrapped _ _ _ _ _ _ (fun r => idle_in _ _ _) (lt_of_not_ge l),dual_tail,
    Bridge.product,dual_product,dual_product,← rep_mul (dual_rotation x),
    ← _root_.mul_inv_rev,segment,if_neg l,through,through,dual_entry]

end Aux
end Charge

#print axioms Charge.Aux.read_dual

end YMCS.Torus.WilsonLoop.Time
