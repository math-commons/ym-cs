import LoopTimeChainLift
/-!
# The enlarged dynamics restrict to the original Wilson evolution, including all contact states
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

namespace Lift
variable (B : Lift A b)
include B
variable [CompleteSpace E]

variable (e : (u : Filter Index) ≤ tower) (a : Law l μ u C Q₀ S)
include e a

lemma wire_inner (x y : History) {t : ℝ≥0} (p : 0 < t) :
    ⟪B.L (v (Panel.line x)),(A.flow e a).T t (B.L (v (Panel.line y)))⟫_ℂ =
      overlap S x (later t y) := by
  rw [B.state,B.state]
  let z := Delay.basic e t
  change ⟪_,A.T z _⟫_ℂ = _
  rw [A.shift,A.inner]
  refine tendsto_nhds_unique_of_eventuallyEq (R.limit _ _)
    (a.timed.splice x y p (z.at_time C)) ?_
  refine Eventually.of_forall fun i => ?_
  simp only [observed,push,Chain.shift_fn,B.history,as_read]
  simp only [site,pair_eq,read_reverse,read_real]
  rfl

theorem history_shift (x : History) (t : ℝ≥0) :
    (A.flow e a).T t (B.L (v (Panel.line x))) =
      B.L (v (Panel.line (later t x))) := by
  rcases (show 0 ≤ t from bot_le).eq_or_lt with h|p
  · rw [← h,(A.flow e a).start,History.later_zero]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  let D := A.flow e a
  let f := fun x => B.L (v (Panel.line x))
  have k : ⟪D.T t (f x),D.T t (f x)⟫_ℂ = overlap S (later t x) (later t x) := by
    rw [D.symm,← D.law,a.timed.euclidean.balanced]
    exact B.wire_inner e a x x (add_pos p p)
  have y : ⟪f (later t x),D.T t (f x)⟫_ℂ = overlap S (later t x) (later t x) :=
    B.wire_inner e a _ _ p
  have z : ⟪f (later t x),f (later t x)⟫_ℂ = overlap S (later t x) (later t x) := by
    rw [show f (later t x) = B.L _ from rfl,B.L.inner_map_map,b.inner,P.loops a.timed]
  have r : ⟪D.T t (f x),f (later t x)⟫_ℂ = overlap S (later t x) (later t x) := by
    rw [← inner_conj_symm,y,← z,inner_conj_symm]
  change ⟪D.T t (f x) - f (later t x),D.T t (f x) - f (later t x)⟫_ℂ = _
  rw [inner_sub_left,inner_sub_right,inner_sub_right,k,y,z,r,sub_self]

end Lift

end Chains
end Mixed

#print axioms Mixed.Chains.Lift.wire_inner
#print axioms Mixed.Chains.Lift.history_shift

end YMCS.Torus.WilsonLoop.Time
