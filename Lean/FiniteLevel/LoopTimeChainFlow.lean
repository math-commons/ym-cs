import LoopTimeChainCollapse
/-!
# Physical mixed dynamics and the role of unresolved shifts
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

namespace System
variable (A : System R ω)
include A
variable [CompleteSpace E]

variable (e : (u : Filter Index) ≤ tower) (a : Law l μ u C Q₀ S)
include e a

omit a [CompleteSpace E] in
lemma zero : A.T (Delay.basic e 0) = 1 := by
  apply A.at_zero
  exact Eventually.of_forall fun i => by simp [Delay.basic,ticks]

lemma compose (s t : ℝ≥0) : A.T (Delay.basic e (s+t)) =
    A.T (Delay.basic e s) * A.T (Delay.basic e t) := by
  rcases (show 0 ≤ s from bot_le).eq_or_lt with h|h
  · rw [← h,zero_add,A.zero e,one_mul]
  rw [← A.time_add]
  exact A.same_time e a rfl (add_pos_of_pos_of_nonneg h zero_le)

def flow : CommonTime.Flow E where
  T s := A.T (Delay.basic e s)
  start x := by rw [A.zero e];rfl
  law s t x := by rw [A.compose e a];rfl
  contract s x := A.time_norm _ _
  symm s x y := A.symmetric _ _ _

lemma physical (w : Delay u) (p : 0 < w.date) :
    A.T w = (A.flow e a).T w.date :=
  A.same_time e a rfl p

lemma shift_physical (w : Delay u) (p : 0 < w.date) (x : Chain u) :
    (A.flow e a).T w.date (ω x) = ω (x.shift w) := by
  rw [← A.physical e a _ p,A.shift]
  rfl

open Transfer

lemma null_on_support {w : Delay u} (p : w.date = 0)
    {x : E} (q : x ∈ Transfer.support (A.flow e a)) : A.T w x = x := by
  have h := (continuous_on_support _ q).tendsto 0
  rw [(A.flow e a).start] at h
  refine tendsto_nhds_unique (((A.T w).continuous.tendsto _).comp
    (h.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0)))) ?_
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t b
  have v := A.null_absorbed e a p (show 0 < (Delay.basic e t).date from b)
  rw [A.time_add] at v
  exact (DFunLike.congr_fun v x).symm

end System

end Chains
end Mixed

#print axioms Mixed.Chains.System.zero
#print axioms Mixed.Chains.System.compose
#print axioms Mixed.Chains.System.flow
#print axioms Mixed.Chains.System.physical
#print axioms Mixed.Chains.System.shift_physical
#print axioms Mixed.Chains.System.null_on_support

end YMCS.Torus.WilsonLoop.Time
