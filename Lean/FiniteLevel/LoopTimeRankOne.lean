import LoopTimeRankPhysical
/-!
# Rank one gives a single vacuum line and quantitative connected clustering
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

omit [CompleteSpace E] in
lemma single {D : Flow E} (k : Module.finrank ℂ (fixedSpace D) = 1) {v : E}
    (h : invariant D v) (g : ‖v‖ = 1) : ∀ x, invariant D x → ∃ c : ℂ, c • v = x := by
  let w : fixedSpace D := ⟨v,(fixed_iff _).mpr h⟩
  have y : w ≠ 0 := by
    intro i
    have j : v = 0 := congrArg Subtype.val i
    simp [j] at g
  have f := (finrank_eq_one_iff_of_nonzero w y).mp k
  intro x p
  have d : (⟨x,(fixed_iff _).mpr p⟩ : fixedSpace D) ∈ Submodule.span ℂ ({w} : Set _) := by
    rw [f];trivial
  obtain ⟨c,u₁⟩ := Submodule.mem_span_singleton.mp d
  exact ⟨c,congrArg Subtype.val u₁⟩

omit [CompleteSpace E] in
lemma cluster {D : Flow E} (k : Module.finrank ℂ (fixedSpace D) = 1) (q : Gap D μ) {v : E}
    (h : invariant D v) (g : ‖v‖ = 1) (x y : E) (t : ℝ≥0) :
    ‖⟪x,D.T t y⟫_ℂ - ⟪x,v⟫_ℂ * ⟪v,y⟫_ℂ‖ ≤
      ‖x‖ * (Real.exp (-(t:ℝ)*μ) * ‖y - ⟪v,y⟫_ℂ • v‖) := by
  have a : excited D (y - ⟪v,y⟫_ℂ • v) := by
    intro z p
    obtain ⟨c,rfl⟩ := single k h g z p
    rw [inner_smul_left,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,g]
    simp
  have j := (norm_inner_le_norm (𝕜:=ℂ) x (D.T t (y - ⟪v,y⟫_ℂ • v))).trans
    (mul_le_mul_of_nonneg_left (q _ a t) (norm_nonneg _))
  rw [map_sub,map_smul,h,inner_sub_right,inner_smul_right,mul_comm ⟪v,y⟫_ℂ] at j
  exact j

include e law A in
theorem unique (s : Scalar l 1) {v : E} (h : invariant (A.flow e law) v) (g : ‖v‖ = 1) :
    ∀ x, invariant (A.flow e law) x → ∃ c : ℂ, c • v = x := by
  obtain ⟨_,a,z⟩ := dimension e law A s
  exact single (le_antisymm (by simpa using z) a) h g

end Rank
end Mixed

#print axioms Mixed.Rank.single
#print axioms Mixed.Rank.cluster
#print axioms Mixed.Rank.unique

end YMCS.Torus.WilsonLoop.Time
