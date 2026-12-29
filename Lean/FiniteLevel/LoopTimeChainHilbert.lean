import LoopTimeChainKernel
/-!
# Completion of the full mixed history kernel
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
open UniformSpace

lemma Kernel.hermitian (R : Kernel l u C) (x y : Chain u) : R.val x y = conj (R.val y x) :=
  LinkRP.adjoint_entry (R.positive ![x,y]) 0 1


abbrev Formal (u : Ultrafilter Index) := Chain u →₀ ℂ

def form (K : Kernel l u C) (f g : Formal u) :=
  f.sum fun x z => g.sum fun y w => conj z * w * K.val x y

lemma Kernel.nonnegative (K : Kernel l u C) (f : Formal u) : 0 ≤ form K f f := by
  have h := K.positive (fun i : f.support => i.val) (fun i => f i.val)
  unfold form
  rw [Finsupp.sum_comm]
  refine h.trans_eq ?_
  let k := fun x y => conj (f y) * f x * K.val y x
  calc
    _ = ∑ i : f.support, ∑ j : f.support, k i.val j.val :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold k; ring
    _ = ∑ i ∈ f.support, ∑ j ∈ f.support, k i j := by
      have d (i) : ∑ j : f.support, k i j.val = ∑ j ∈ f.support, k i j :=
        sum_attach _ _
      simp only [d]
      exact sum_attach f.support (fun i => ∑ j ∈ f.support, k i j)
    _ = _ := rfl

abbrev Kernel.space (K : Kernel l u C) : PreInnerProductSpace.Core ℂ (Formal u) where
  inner := form K
  conj_inner_symm f g := by
    unfold form
    rw [Finsupp.sum_comm]
    simp only [map_finsuppSum,map_mul,starRingEnd_self_apply,← K.hermitian]
    simp only [mul_comm]
  add_left f g h := by
    unfold form
    rw [Finsupp.sum_add_index'] <;> simp [← Finsupp.sum_add,add_mul]
  smul_left f g h := by
    unfold form
    rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum,← mul_assoc]
  re_inner_nonneg f := (Complex.nonneg_iff.mp (K.nonnegative f)).1

structure Realized (K : Kernel l u C) (φ : Chain u → E) : Prop where
  inner : ∀ x y, ⟪φ x,φ y⟫_ℂ = K.val x y
  total : Dense (Submodule.span ℂ (Set.range φ) : Set E)

lemma single_form (K : Kernel l u C) (x y : Chain u) :
    form K (Finsupp.single x 1) (Finsupp.single y 1) = K.val x y := by
  simp [form,Finsupp.sum_single_index]

theorem Kernel.hilbert (K : Kernel l u C) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H),
      CompleteSpace H ∧ ∃ ψ : Chain u → H, Realized K ψ := by
  letI : PreInnerProductSpace.Core ℂ (Formal u) := K.space
  letI : SeminormedAddCommGroup (Formal u) := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜:=ℂ)
  letI : InnerProductSpace ℂ (Formal u) := InnerProductSpace.ofCore K.space
  let ψ : Chain u → Completion (Formal u) := fun x => Completion.coe' (Finsupp.single x (1:ℂ))
  refine ⟨Completion (Formal u),inferInstance,inferInstance,inferInstance,ψ,?_,?_⟩
  · intro x y
    exact (Completion.inner_coe (𝕜:=ℂ) (Finsupp.single x (1:ℂ)) (Finsupp.single y (1:ℂ))).trans
      (single_form K x y)
  refine Dense.mono ?_ (show Dense (Set.range (Completion.coe' (α:=Formal u))) from
    Completion.denseRange_coe)
  rintro _ ⟨f,rfl⟩
  let U := Submodule.span ℂ (Set.range ψ)
  change Completion.coe' f ∈ U
  induction f using Finsupp.induction with
  | zero => exact U.zero_mem
  | single_add x c g _ _ ih =>
    rw [Completion.coe_add]
    apply U.add_mem _ ih
    have v : ψ x ∈ U := Submodule.subset_span (Set.mem_range_self _)
    have i : Finsupp.single x c = c • Finsupp.single x (1:ℂ) := by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [i,Completion.coe_smul]
    exact U.smul_mem _ v



end Chains
end Mixed

#print axioms Mixed.Chains.Kernel.hermitian
#print axioms Mixed.Chains.Kernel.nonnegative
#print axioms Mixed.Chains.Kernel.space
#print axioms Mixed.Chains.single_form
#print axioms Mixed.Chains.Kernel.hilbert

end YMCS.Torus.WilsonLoop.Time
