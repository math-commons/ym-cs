import LoopTimeSwapGap
/-!
# An exact activity test away from the zero-time contact sector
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

def Survives (C : Family) (l : ℕ) (u : Ultrafilter Index) :=
  ∃ (x : Chain u) (ε : ℝ), 0 < ε ∧ ∀ᶠ i in (u : Filter Index),
    ε ≤ secondDifference (row x C l i) 2

include A e law

theorem signal_iff : Active (reduced (A.flow e law)) ↔
    ∃ x : Chain u, 0 < CommonTime.energy (A.flow e law) (ω x) 2 := by
  let D := A.flow e law
  have g : generates (reduced D) (project D ∘ ω) :=
    generates_of_total (reduced D) (total_projected D A.total)
  rw [signal _ g (Transfer.injective D zero_lt_one)]
  exact exists_congr fun x => by
    rw [Function.comp_apply,reduced_energy D _ (by norm_num : 0 < 2)]

include prep in
theorem active : Active (reduced (A.flow e law)) ↔ Survives C l u := by
  rw [signal_iff]
  constructor
  · rintro ⟨x,p⟩
    obtain ⟨ε,k,t⟩ := exists_between p
    exact ⟨x,ε,k,((positive_bend e prep law A x 2 (by decide)).eventually_const_lt t).mono
      (fun _ y => y.le)⟩
  rintro ⟨x,ε,k,q⟩
  exact ⟨x,k.trans_le (ge_of_tendsto (positive_bend e prep law A x 2 (by decide)) q)⟩

end Swap
end Mixed

#print axioms Mixed.Swap.signal_iff
#print axioms Mixed.Swap.active

end YMCS.Torus.WilsonLoop.Time
