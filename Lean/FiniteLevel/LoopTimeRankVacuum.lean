import LoopTimeRankDimension
/-!
# The constant history gives a stationary unit for every realization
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

open Corridor CommonTime

include e law A in
theorem vacuum : ∃ x : Chain u,
    (∀ i, x.fn C l i = 1) ∧ invariant (A.flow e law) (ω x) ∧ ‖ω x‖ = 1 := by
  obtain ⟨x,h⟩ := Chains.of_local e (Local.basic InfiniteBox.empty)
  have p (i) : x.fn C l i = 1 := (h C l i).trans (Chains.blank _ _)
  refine ⟨x,p,fun t => ?_,?_⟩
  · change A.T (Delay.basic e t) (ω x) = _
    rw [A.shift]
    apply A.toRealized.coincide
    exact Eventually.of_forall fun i => by rw [Chains.push,Chain.shift_fn,p]; rfl
  have q : R.val x x = 1 := by
    refine tendsto_nhds_unique (R.limit x x) (tendsto_const_nhds.congr' ?_)
    filter_upwards [law.timed.grows.thermal] with i y
    simp only [Chains.observed,site,p,Pi.one_apply,map_one,mul_one]
    exact (moment_one _ _ (C i) (cube_even _ _) y).symm
  have z : ‖ω x‖^2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜:=ℂ),A.inner,q]
    rfl
  nlinarith [norm_nonneg (ω x)]

end Rank
end Mixed

#print axioms Mixed.Rank.vacuum

end YMCS.Torus.WilsonLoop.Time
