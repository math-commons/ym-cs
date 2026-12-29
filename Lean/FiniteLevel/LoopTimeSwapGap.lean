import LoopTimeSwapLimit
/-!
# A gap throughout the enlarged Wilson and clover history space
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

variable [CompleteSpace E] {R : Chains.Kernel l u C} {ω : Chain u → E}
variable (A : Chains.System R ω)

open Transfer CommonTime
variable (h : Scalar l r)

include A e prep law h

theorem energy_bound (v : Local) : ∃ D : ℝ, ∀ x : Chain u, x.final = v →
    ∀ j : ℕ, 0 < j →
      CommonTime.energy (A.flow e law) (ω x) j ≤ D * Real.exp (-μ)^j := by
  obtain ⟨D,q⟩ := clamp e prep law h v
  refine ⟨D,fun x p j t => le_of_tendsto (positive_bend e prep law A x j t) ?_⟩
  filter_upwards [q x p,prep.larger.eventually (eventually_ge_atTop j)] with i y b
  change j ≤ i.1 at b
  exact y _ (by omega)

theorem spectral_bound (x : Chain u) :
    Below (distribution (A.flow e law) (ω x)) (Real.exp (-μ)) := by
  obtain ⟨D,q⟩ := energy_bound e prep law A h x.final
  exact cutoff_energy _ _ (Real.exp_pos _).le
    ⟨D,((eventually_gt_atTop (0:ℕ)).mono (q x rfl)).frequently⟩

theorem gap (p : 0 < μ) : Gap (A.flow e law) μ :=
  (gap_support _ (generates_of_total _ A.total) p).mpr (spectral_bound e prep law A h)

theorem physical_gap (p : 0 < μ) : Gap (reduced (A.flow e law)) μ :=
  (gap_reduced _).mpr (gap e prep law A h p)

end Swap
end Mixed

#print axioms Mixed.Swap.energy_bound
#print axioms Mixed.Swap.spectral_bound
#print axioms Mixed.Swap.gap
#print axioms Mixed.Swap.physical_gap

end YMCS.Torus.WilsonLoop.Time
