import LoopTimeRankBound
/-!
# Projection away from contact preserves exactly the stationary space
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

variable (e : (u : Filter Index) ≤ tower)
    (b : Prepared (u : Filter Index) l μ Prod.fst Prod.snd)
variable (law : Law l μ u C Q₀ S)
variable [CompleteSpace E] {R : Chains.Kernel l u C} {ω : Chain u → E}
variable (A : Chains.System R ω) (W : Fin m → Chain u)

open CommonTime Transfer
open InfiniteBox (fixedSpace fixed_iff)
variable (s : Scalar l r)

def reduceFixed (D : Flow E) : fixedSpace (reduced D) ≃ₗ[ℂ] fixedSpace D where
  toFun x := ⟨x.val.val,(fixed_iff _).mpr ((invariant_reduced D x).mp ((fixed_iff _).mp x.property))⟩
  invFun x :=
    let y : Transfer.support D := ⟨x.val,invariant_mem D ((fixed_iff _).mp x.property)⟩
    ⟨y,(fixed_iff _).mpr ((invariant_reduced D y).mpr ((fixed_iff _).mp x.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include e law A s in
theorem physical_dimension :
    FiniteDimensional ℂ (fixedSpace (reduced (A.flow e law))) ∧
      1 ≤ Module.finrank ℂ (fixedSpace (reduced (A.flow e law))) ∧
        Module.finrank ℂ (fixedSpace (reduced (A.flow e law))) ≤ r^2 := by
  obtain ⟨k,h,t⟩ := dimension e law A s
  let L := reduceFixed (A.flow e law)
  haveI := k
  exact ⟨FiniteDimensional.of_injective L.toLinearMap L.injective,h.trans_eq L.finrank_eq.symm,
    L.finrank_eq.trans_le t⟩

end Rank
end Mixed

#print axioms Mixed.Rank.reduceFixed
#print axioms Mixed.Rank.physical_dimension

end YMCS.Torus.WilsonLoop.Time
