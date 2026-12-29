import LoopTimeChainTime
/-!
# A common operator algebra for Wilson insertions and microscopic translations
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

structure System (R : Kernel l u C) (ω : Chain u → E) extends Realized R ω where
  T : Delay u → E →L[ℂ] E
  M : ℕ → E →L[ℂ] E
  contract : ∀ z, ‖T z‖ ≤ 1
  short : ∀ j, ‖M j‖ ≤ 1
  shift : ∀ z x, T z (ω x) = ω (push z x)
  insert : ∀ j x, M j (ω x) = ω (label j x)

theorem Realized.system [CompleteSpace E] (h : Realized R ω) : Nonempty (System R ω) := by
  choose T k p using h.shift_map
  choose M r e using h.map
  exact ⟨h,T,M,k,r,p,e⟩

namespace System
variable (A : System R ω)
include A

lemma agree {s t : Delay u} (p : s.tick =ᶠ[(u : Filter Index)] t.tick) : A.T s = A.T t := by
  apply ContinuousLinearMap.ext_on A.total
  rintro _ ⟨x,rfl⟩
  rw [A.shift,A.shift]
  refine A.toRealized.coincide ?_
  filter_upwards [p] with i h
  simp only [push,Chain.shift_fn,h]

lemma time_add (s t : Delay u) : A.T (s.add t) = A.T s * A.T t := by
  apply ContinuousLinearMap.ext_on A.total
  rintro _ ⟨x,rfl⟩
  change A.T _ _ = A.T s (A.T t _)
  rw [A.shift,A.shift,A.shift]
  refine A.toRealized.coincide (Eventually.of_forall fun i => ?_)
  simp only [push,Chain.shift_fn,Delay.add,tr_tr]

lemma time_norm (s : Delay u) (x : E) : ‖A.T s x‖ ≤ ‖x‖ :=
  ((A.T s).le_of_opNorm_le (A.contract _) x).trans_eq (one_mul _)

lemma commute (j k : ℕ) : Commute (A.M j) (A.M k) := by
  change (A.M j).comp (A.M k) = (A.M k).comp (A.M j)
  apply ContinuousLinearMap.ext_on A.total
  rintro _ ⟨x,rfl⟩
  simp only [ContinuousLinearMap.comp_apply,A.insert]
  refine A.toRealized.coincide (Eventually.of_forall fun i => ?_)
  funext U
  simp only [label,Chain.insert_fn,attach]
  exact mul_left_comm _ _ _

variable [CompleteSpace E]

lemma time_selfadjoint (z : Delay u) : IsSelfAdjoint (A.T z) := by
  change ContinuousLinearMap.adjoint (A.T z) = A.T z
  apply ContinuousLinearMap.ext_on A.total
  rintro _ ⟨x,rfl⟩
  apply A.toRealized.ext
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,A.shift,A.shift,A.inner,A.inner,R.balanced]

lemma selfadjoint (j : ℕ) : IsSelfAdjoint (A.M j) := by
  change ContinuousLinearMap.adjoint (A.M j) = A.M j
  apply ContinuousLinearMap.ext_on A.total
  rintro _ ⟨x,rfl⟩
  apply A.toRealized.ext
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,A.insert,A.insert,A.inner,A.inner,R.insert]

lemma symmetric (z : Delay u) (x y : E) : ⟪A.T z x,y⟫_ℂ = ⟪x,A.T z y⟫_ℂ := by
  have h : ContinuousLinearMap.adjoint (A.T z) = A.T z := A.time_selfadjoint z
  simpa only [h] using ContinuousLinearMap.adjoint_inner_left (A.T z) y x

end System

end Chains
end Mixed

#print axioms Mixed.Chains.Realized.system
#print axioms Mixed.Chains.System.agree
#print axioms Mixed.Chains.System.time_add
#print axioms Mixed.Chains.System.time_norm
#print axioms Mixed.Chains.System.commute
#print axioms Mixed.Chains.System.time_selfadjoint
#print axioms Mixed.Chains.System.selfadjoint
#print axioms Mixed.Chains.System.symmetric

end YMCS.Torus.WilsonLoop.Time
