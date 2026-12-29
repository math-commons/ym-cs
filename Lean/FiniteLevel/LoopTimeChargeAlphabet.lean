import LoopTimeChargeWitness
import LoopTimeChargeLabels
/-!
# Unit-separated words over precisely the 2k nonconstant low characters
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

variable {I : Type} {G : Grid I} {f : Filter I} {k : ℕ} {t : ℝ≥0}

variable {i m : ℕ}

open Transfer

def letter (i : ℕ) (a : Fin (2*k)) := compressed A i (wilsonPoly (a.val+1))

def ground := Transfer.project A.flow A.vacuum

lemma ground_live : ground A ≠ 0 := by
  intro z
  have y := project_mem A.flow (invariant_mem _ A.fixed)
  rw [show Transfer.project A.flow A.vacuum = 0 from z,Submodule.coe_zero] at y
  have b := A.vacuum_unit
  rw [← y,norm_zero] at b
  exact zero_ne_one b

lemma ground_fixed : CommonTime.invariant (reduced A.flow) (ground A) := by
  intro t
  rw [ground,commute_projection,A.fixed]

def wordState (i : ℕ) (w : List (Fin (2*k))) : Active A :=
  Reach.act (Reach.gates (reduced A.flow) (letter A i)) (ground A) w

lemma wordState_nil (i k : ℕ) : wordState A (k:=k) i [] = ground A := rfl

lemma wordState_cons (i : ℕ) (m : Fin (2*k)) (w : List (Fin (2*k))) :
    wordState A i (m::w) = (reduced A.flow).T 1 (letter A i m (wordState A i w)) := rfl

lemma wordState_single (i : ℕ) (m : Fin (2*k)) :
    wordState A i [m] =
      (reduced A.flow).T 1 (Transfer.project A.flow (windVector A i (m.val+1))) := by
  rw [wordState_cons,wordState_nil]
  change (reduced A.flow).T 1 (compress _ _ (Transfer.project A.flow A.vacuum)) = _
  rw [compress_apply,project_mem _ (invariant_mem _ A.fixed)]
  rfl

end Charge

#print axioms Charge.ground_live
#print axioms Charge.ground_fixed
#print axioms Charge.wordState_nil
#print axioms Charge.wordState_cons
#print axioms Charge.wordState_single

end YMCS.Torus.WilsonLoop.Time
