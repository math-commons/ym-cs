import LoopTimeChargeObstruction
/-!
# The discarded component of a Wilson state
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
open scoped NNReal InnerProductSpace
open Grid (Data)
open History
open Polynomial
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model S E)

open Transfer

def discarded (x : E) : contact A.flow := ⟨x - (Transfer.project A.flow x:E), by
  change A.flow.T 1 _ = 0
  rw [map_sub,propagate_project _ zero_lt_one,sub_self]⟩

lemma discarded_norm (x : E) :
    ‖discarded A x‖^2 = ‖x‖^2 - ‖Transfer.project A.flow x‖^2 :=
  (contact_weight A.flow x).symm

lemma discarded_inner (x y : E) :
    ⟪discarded A x,discarded A y⟫_ℂ =
      ⟪x,y⟫_ℂ - ⟪Transfer.project A.flow x,Transfer.project A.flow y⟫_ℂ :=
  (corner A.flow x y).symm

lemma discarded_zero (x : E) : discarded A x = 0 ↔ x ∈ Transfer.support A.flow := by
  rw [← norm_eq_zero,← sq_eq_zero_iff,discarded_norm,sub_eq_zero,eq_comm,no_loss]

end Charge

#print axioms Charge.discarded_norm
#print axioms Charge.discarded_inner
#print axioms Charge.discarded_zero

end YMCS.Torus.WilsonLoop.Time
