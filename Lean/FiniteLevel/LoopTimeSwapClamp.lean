import LoopTimeSwapRoom
/-!
# Thermal decay with a constant independent of the earlier Wilson operators and dates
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

namespace Swap
open LengthChange (Port rect)
open BoxControl (cut)
open InfiniteBox (large)
open Padding (Together)
open Chains (Chain Delay)
variable {a b r s t n m : ℕ}

open Corridor
variable (e : (u : Filter Index) ≤ tower)
variable (prep : Prepared (u : Filter Index) l μ Prod.fst Prod.snd)
variable (law : Law l μ u C Q₀ S)

variable (h : Scalar l r)
include h e prep law

theorem clamp (v : Local) : ∃ D : ℝ, ∀ x : Chain u, x.final = v →
    ∀ᶠ i in (u : Filter Index), ∀ j, j ≤ 2*i.1 →
      secondDifference (row x C l i) j ≤ D * Real.exp (-μ)^j := by
  obtain ⟨B,g⟩ := late h e prep C v
  obtain ⟨M,_,k⟩ := long_bound e prep law v
  refine ⟨max (2*M) B,?_⟩
  rintro x rfl
  filter_upwards [g x rfl,k x rfl,law.timed.grows.thermal] with i t y hot
  have p : 0 ≤ Bath.step i.2 := by unfold Bath.step;positivity
  exact weighted_maximum _ (Real.exp_pos _)
    ((Envelope.base hot p y).trans (le_max_left _ _))
    (t.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    (fun j q => Envelope.tilt hot p y j q _)

end Swap
end Mixed

#print axioms Mixed.Swap.clamp

end YMCS.Torus.WilsonLoop.Time
