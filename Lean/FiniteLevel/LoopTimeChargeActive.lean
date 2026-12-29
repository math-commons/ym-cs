import LoopTimeChargeDates
import LoopTimeJump
/-!
# Projected winding states obey the same positive-time ceiling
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

theorem active_ceiling (l : 2*k ≤ m) {b : ℝ}
    (p : ∀ᶠ j in f, Real.exp (-((m:ℝ)-2*k)^2/16 * lengthOverBeta G j) ≤ b) :
    ‖Transfer.project A.flow (windVector A i m)‖^2 ≤ b := by
  have u := (weak_limit A.flow (windVector A i m) (windVector A i m)).norm
  rw [inner_self_eq_norm_sq_to_K] at u
  change Tendsto _ _ (𝓝 ‖(↑‖Transfer.project A.flow (windVector A i m)‖:ℂ)^2‖) at u
  rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)] at u
  refine le_of_tendsto u ?_
  filter_upwards [self_mem_nhdsWithin] with s q
  refine le_of_tendsto (polynomial_limit A h i s (wilsonPoly m) (wilsonPoly m)).norm ?_
  filter_upwards [sampled_ceiling h.grows a v l (show 0 < s from q),p] with j z r
  exact z.trans r

end Charge

#print axioms Charge.active_ceiling

end YMCS.Torus.WilsonLoop.Time
