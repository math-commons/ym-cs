import LoopTimeSwapResult
/-!
# The exact one-third thermal schedule for the rank comparison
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

namespace Rank
open BoxControl (cut full arm)
open InfiniteBox (periods large sheet)
open Chains (Chain Delay)
variable {m n r d : ℕ}

def span (n : ℕ) := 3*n+1
def thin (w : Mesh 1) (n : ℕ) := sheet w (large n) (span n)
def region (n : ℕ) := periods (large n) (large n) (span n)

open InfiniteBox
variable {P : Plan m}

lemma comparable : Comparable atTop region := by
  refine ⟨fun n => 2*(n:ℝ),4,by norm_num,tendsto_natCast_atTop_atTop.const_mul_atTop two_pos,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n h
  have t : (1:ℝ) ≤ n := by exact_mod_cast h
  intro i
  fin_cases i <;> simp [region,span,periods,large,BoxControl.length] <;>
    constructor <;> linarith

lemma cleared (p : Function.Injective P.pos) :
    ∀ᶠ n in atTop, Clear P (region n) := by
  have y : Tendsto (fun n => span n : ℕ → ℕ) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ span n by unfold span;omega) tendsto_id
  have z : Tendsto large atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ large n by unfold large;omega) tendsto_id
  filter_upwards [y.eventually (moved p).rooms,z.eventually (moved p).rooms] with n q h
  exact (shift_clear ..).mp (inside (moved p) h h q).clear


end Rank
end Mixed

#print axioms Mixed.Rank.comparable
#print axioms Mixed.Rank.cleared

end YMCS.Torus.WilsonLoop.Time
