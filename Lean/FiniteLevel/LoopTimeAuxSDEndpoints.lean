import LoopTimeAuxSDCube
import BeamReverse
/-!
# The four signed transfer endpoints are the local Dirac terms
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

open Beam

lemma sign_first : 2 * sign (0:T n) t = 1 := by
  rw [sign,halfSign_eq,if_neg (Fin.zero_le _).not_gt]
  norm_num

lemma upper_first (U : Field N) :
    Track.opened e x true true 0 0 U = localPair e x true true 0 U := by
  rw [Track.opened,physical_identity,local_upper,physicalFactor,sign_first]
  simp [spinSign,rowPhase]

lemma lower_first (U : Field N) :
    Track.opened e x false false 0 0 U = -(edgeSign (0:T n) * nextPair e x false 0 U) := by
  rw [Track.opened,physical_identity,next_pair,physicalFactor,sign_first]
  simp [spinSign,rowPhase]

lemma lower_last (U : Field N) :
    returned e x false false 0 (Fin.last n) U = localPair e x false false 0 U := by
  have z := local_lower e x false (Fin.last n)
  rw [finRotate_last] at z
  rw [returned,reverse_identity,z,physicalFactor,sign_first]
  simp [spinSign,rowPhase,edgeSign]

lemma upper_last (U : Field N) :
    returned e x true true 0 (Fin.last n) U =
      -(edgeSign (Fin.last n) * prevPair e x true (Fin.last n) U) := by
  have z := prev_pair e x true (Fin.last n)
  rw [finRotate_last] at z
  rw [returned,reverse_identity,z,physicalFactor,sign_first]
  simp [spinSign,rowPhase,edgeSign]

end Aux
end Charge

#print axioms Charge.Aux.sign_first
#print axioms Charge.Aux.upper_first
#print axioms Charge.Aux.lower_first
#print axioms Charge.Aux.lower_last
#print axioms Charge.Aux.upper_last

end YMCS.Torus.WilsonLoop.Time
