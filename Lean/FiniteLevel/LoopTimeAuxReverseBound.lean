import LoopTimeAuxReturned
/-!
# Signed bound on an open Wilson line in the reverse temporal direction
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

open Track Interlace
variable {β : ℝ} {f : T n → Links N → ℂ}

variable (d : EvenBox N) (b : 1 ≤ β) (k : ℕ)
  (a : ∀ i, Continuous (f i)) (u : ∀ i X, ‖f i X‖ ≤ 1)
include d b a u

theorem returned_bound : ‖lineMean e β k f (returned e x p q s t)‖ ≤ 12 := by
  have l (g) : Commute (emitGate p x) (carrier x g) := (emit_comm _ _ _).symm
  have r (g) : Commute (absorbGate q x) (carrier x g) := (absorb_comm _ _ _).symm
  rw [returned_eq]
  have h := pair_charge p s t _ _ (emit_bound p x) (absorb_bound q x)
  exact (reverse_wire e x (fun i g => start_comm p s i (l g))
    (fun i g => stop_comm p s t i (l g) (r g)) a u d b k).trans
    ((mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 6)).trans (by norm_num))

theorem reverse_bound : ‖lineMean e β k f (backPhysical e x p q s t)‖ ≤ 12 := by
  rw [← Track.phase e (O:=returned e x p q s t) (physicalFactor_norm p q s t)
    (reverse_identity e x p q s t)]
  exact returned_bound e x p q s t d b k a u

end Aux
end Charge

#print axioms Charge.Aux.returned_bound
#print axioms Charge.Aux.reverse_bound

end YMCS.Torus.WilsonLoop.Time
