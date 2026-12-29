import LoopTimeRankVacuum
/-!
# The scalar thermal test bounds all mixed stationary states by the squared rank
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

open CommonTime
open InfiniteBox (fixedSpace fixed_iff)
variable (s : Scalar l r)
include e law A s

theorem dimension :
    FiniteDimensional ℂ (fixedSpace (A.flow e law)) ∧
      1 ≤ Module.finrank ℂ (fixedSpace (A.flow e law)) ∧
        Module.finrank ℂ (fixedSpace (A.flow e law)) ≤ r^2 := by
  obtain ⟨F₀,z,d,ν,f,p,w,v,a⟩ := s
  have q : Scalar l r := ⟨F₀,z,d,ν,f,p,w,v,a⟩
  have h := tower_budget f a p v e
  have law' : Law l ν u C Q₀ S :=
    ⟨law.clovers,law.spatial,law.timed,law.reconstructed,bath_gap h law.timed v⟩
  obtain ⟨g,k⟩ := invariant_bound e h law' A q f a p v
  obtain ⟨x,_,t,y⟩ := vacuum e law A
  have j : (⟨ω x,(fixed_iff _).mpr t⟩ : fixedSpace (A.flow e law)) ≠ 0 := by
    intro d₀
    have z₀ : ω x = 0 := congrArg Subtype.val d₀
    simp [z₀] at y
  haveI : Nontrivial (fixedSpace (A.flow e law)) := ⟨_,_,j⟩
  haveI : FiniteDimensional ℂ (fixedSpace (A.flow e law)) := g
  exact ⟨g,Module.finrank_pos,k.trans (Nat.pow_le_pow_left w 2)⟩

end Rank
end Mixed

#print axioms Mixed.Rank.dimension

end YMCS.Torus.WilsonLoop.Time
