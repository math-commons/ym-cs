import LoopTimeChargeActive
import LoopTimeAtoms
/-!
# Explicit lower bound on killed spectral weight at fixed physical length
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
variable [f.NeBot]
variable (h : G.HasLimit f k S) (a : Winds G f i) (v : Tendsto G.beta f atTop)
include h a v

theorem fixed_ceiling (l : 2*k ≤ m) {c : ℝ}
    (e : ∀ᶠ j in f, c ≤ lengthOverBeta G j) :
    ‖Transfer.project A.flow (windVector A i m)‖^2 ≤
      Real.exp (-((m:ℝ)-2*k)^2/16 * c) := by
  refine active_ceiling A h a v l ?_
  filter_upwards [e] with j z
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left z
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))

theorem contact_floor (l : 2*k ≤ m) {c : ℝ}
    (e : ∀ᶠ j in f, c ≤ lengthOverBeta G j) :
    1/((m:ℝ)+1)^2 - Real.exp (-((m:ℝ)-2*k)^2/16 * c) ≤
      (distribution A.flow (windVector A i m)).real (atom 0) := by
  rw [zero_atom,← contact_weight]
  exact sub_le_sub (norm_floor A h a m) (fixed_ceiling A h a v l e)

end Charge

#print axioms Charge.fixed_ceiling
#print axioms Charge.contact_floor

end YMCS.Torus.WilsonLoop.Time
