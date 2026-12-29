import LoopTimeChargeNormFloor
import LoopTimeWindows
/-!
# All strictly positive dates are distinct on the late circle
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

lemma separated_dates (a : G.Grows f) (b : 0 < t) :
    ∀ᶠ j in f, 0 ≠ (G.round j t : Stamp (G.box j)) := by
  have h := a.rounded (fun _ => (t:ℝ)) tendsto_const_nhds
  filter_upwards [a.positive h b,h.period_lt a] with j p q eq
  exact q.not_ge (Int.le_of_dvd p ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp eq.symm))

lemma sampled_ceiling (h : G.Grows f) (a : Winds G f i)
    (v : Tendsto G.beta f atTop) (l : 2*k ≤ m) (b : 0 < t) :
    ∀ᶠ j in f, ‖sampled G k i t (wilsonPoly m) (wilsonPoly m) j‖ ≤
      Real.exp (-((m:ℝ)-2*k)^2/16 * lengthOverBeta G j) := by
  filter_upwards [h.even,h.thermal,a,separated_dates h b,
    v.eventually (eventually_ge_atTop (((m:ℝ)-2*k)/8))] with j d p w q z
  rw [sampled,w]
  exact (winding_ceiling d p k m q l (by linarith)).2

end Charge

#print axioms Charge.separated_dates
#print axioms Charge.sampled_ceiling

end YMCS.Torus.WilsonLoop.Time
