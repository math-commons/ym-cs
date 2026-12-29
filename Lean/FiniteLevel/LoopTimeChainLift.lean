import LoopTimeChainLoad
/-!
# Isometric inclusion of the time-zero representation intertwining every Wilson multiplier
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

namespace Chains
open Corridor

variable {R : Kernel l u C} {ω : Chain u → E}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {P : Panel.Kernel l u C} {v : Panel.Labelled → H}
variable {A : System R ω} {b : Panel.Representation P v}

structure Lift (A : System R ω) (b : Panel.Representation P v) where
  L : H →ₗᵢ[ℂ] E
  repr : Panel.Labelled → Chain u
  sample : ∀ z i, (repr z).fn C l i = Panel.between C l i z
  state : ∀ z, L (v z) = ω (repr z)

theorem lift [CompleteSpace E] (e : (u : Filter Index) ≤ tower) (a : Law l μ u C Q₀ S)
    (A : System R ω) (b : Panel.Representation P v) : Nonempty (Lift A b) := by
  choose rep p using of_panel e a
  have h (x y) : ⟪ω (rep x),ω (rep y)⟫_ℂ = ⟪v x,v y⟫_ℂ := by
    rw [A.inner,b.inner]
    refine tendsto_nhds_unique_of_eventuallyEq (R.limit _ _) (P.limit _ _) ?_
    exact Eventually.of_forall fun i => by simp only [observed,p,Panel.observed]
  obtain ⟨L,k⟩ := embed (w:=ω ∘ rep) b.total h
  exact ⟨L,rep,p,k⟩

namespace Lift
variable (B : Lift A b)
include B

lemma action (j : ℕ) (x : H) : A.M j (B.L x) = B.L (b.M j x) := by
  have h : (A.M j).comp B.L.toContinuousLinearMap = B.L.toContinuousLinearMap.comp (b.M j) := by
    apply ContinuousLinearMap.ext_on b.total
    rintro _ ⟨z,rfl⟩
    change A.M j (B.L (v z)) = B.L (b.M j (v z))
    rw [B.state,A.insert,b.insert,B.state]
    refine A.toRealized.coincide (Eventually.of_forall fun i => ?_)
    simp only [label,Chain.insert_fn,B.sample,Panel.between_label]
  exact DFunLike.congr_fun h x

lemma clovers (x : Local) (i : Index) :
    (B.repr (Panel.clover x)).fn C l i = x.fn l i := B.sample _ _

lemma history (x : History) (i : Index) :
    (B.repr (Panel.line x)).fn C l i = read (C i) (stamped C i x) := B.sample _ _

variable [CompleteSpace E]

variable (e : (u : Filter Index) ≤ tower) (a : Law l μ u C Q₀ S)
include e a

theorem clover_shift (x : Local) (t : ℝ≥0) :
    (A.flow e a).T t (B.L (v (Panel.clover x))) = B.L (v (Panel.clover (x.later t))) := by
  rw [B.state,B.state]
  change A.T (Delay.basic e t) _ = _
  rw [A.shift]
  refine A.toRealized.coincide (Eventually.of_forall fun i => ?_)
  rw [push,Chain.shift_fn,B.clovers,B.clovers,Local.later_fn]
  rfl

end Lift

end Chains
end Mixed

#print axioms Mixed.Chains.lift
#print axioms Mixed.Chains.Lift.action
#print axioms Mixed.Chains.Lift.clovers
#print axioms Mixed.Chains.Lift.history
#print axioms Mixed.Chains.Lift.clover_shift

end YMCS.Torus.WilsonLoop.Time
