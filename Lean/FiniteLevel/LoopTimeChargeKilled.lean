import LoopTimeChargeFixed
/-!
# Complete annihilation of high-charge winding states at positive times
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

variable (e : Tendsto (lengthOverBeta G) f atTop)
include e

theorem projected_zero (l : 2*k < m) :
    Transfer.project A.flow (windVector A i m) = 0 := by
  have z : 0 < (m:ℝ)-2*k := sub_pos.mpr (by exact_mod_cast l)
  have g : -((m:ℝ)-2*k)^2/16 < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (pow_pos z _)) (by norm_num)
  have b := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg g)
  have r : ‖Transfer.project A.flow (windVector A i m)‖^2 ≤ 0 :=
    ge_of_tendsto b (Eventually.of_forall fun c =>
      fixed_ceiling A h a v l.le (e.eventually (eventually_ge_atTop c)))
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm r (sq_nonneg _)))

theorem killed (l : 2*k < m) (q : 0 < t) : A.flow.T t (windVector A i m) = 0 := by
  rw [← propagate_project _ q,projected_zero A h a v e l,Submodule.coe_zero,map_zero]

theorem contact_member (l : 2*k < m) : windVector A i m ∈ contact A.flow :=
  killed A h a v e l zero_lt_one

end Charge

#print axioms Charge.projected_zero
#print axioms Charge.killed
#print axioms Charge.contact_member

end YMCS.Torus.WilsonLoop.Time
