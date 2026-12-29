import LoopTimeChargeShortMotion
/-!
# Time smoothing leaves the current test unchanged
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

lemma fixed_later {t : ℝ≥0} (p : 0 < t) (x : Active A) :
    CommonTime.invariant (reduced A.flow) ((reduced A.flow).T t x) ↔
      CommonTime.invariant (reduced A.flow) x := by
  constructor
  · intro h s
    apply Transfer.injective A.flow p
    rw [← (reduced A.flow).law,add_comm,(reduced A.flow).law,h]
  intro h
  rw [h]
  exact h

theorem single_motion [f.NeBot] (h : G.HasLimit f k S) (a : Winds G f i)
    (e : Tendsto (lengthOverBeta G) f atTop) (m : Fin (2*k)) :
    ¬ CommonTime.invariant (reduced A.flow) (wordState A i [m]) ↔
      ∃ c : ℝ, 0 < c ∧ ∃ᶠ j in f, c ≤ currentBend G k (m.val+1) 2 j := by
  rw [wordState_single,fixed_later _ zero_lt_one,bend_motion A h a e (Nat.succ_pos _)]

end Charge

#print axioms Charge.fixed_later
#print axioms Charge.single_motion

end YMCS.Torus.WilsonLoop.Time
