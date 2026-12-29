import LoopTimeOS
import BoxTimeRegular
/-!
# Hilbert reconstruction by completion of finite complex combinations of histories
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

open UniformSpace

abbrev Formal := History →₀ ℂ

def form (S : Data) (f g : Formal) :=
  f.sum fun x z => g.sum fun y w => conj z * w * overlap S x y

lemma Euclidean.nonnegative (a : Euclidean S) (f : Formal) : 0 ≤ form S f f := by
  have h := a.positive (fun i : f.support => i.val) (fun i => f i.val)
  unfold form
  rw [Finsupp.sum_comm]
  refine h.trans_eq ?_
  let k := fun x y => conj (f y) * f x * overlap S y x
  calc
    _ = ∑ i : f.support, ∑ j : f.support, k i.val j.val :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold k; ring
    _ = ∑ i ∈ f.support, ∑ j ∈ f.support, k i j := by
      have d (i) : ∑ j : f.support, k i j.val = ∑ j ∈ f.support, k i j :=
        sum_attach _ _
      simp only [d]
      exact sum_attach f.support (fun i => ∑ j ∈ f.support, k i j)
    _ = _ := rfl

abbrev Euclidean.space (a : Euclidean S) : PreInnerProductSpace.Core ℂ Formal where
  inner := form S
  conj_inner_symm f g := by
    unfold form
    rw [Finsupp.sum_comm]
    simp only [map_finsuppSum,map_mul,starRingEnd_self_apply,← a.hermitian]
    simp only [mul_comm]
  add_left f g h := by
    unfold form
    rw [Finsupp.sum_add_index'] <;> simp [← Finsupp.sum_add,add_mul]
  smul_left f g h := by
    unfold form
    rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum,← mul_assoc]
  re_inner_nonneg f := (Complex.nonneg_iff.mp (a.nonnegative f)).1

structure Represents (S : Data) (φ : History → E) : Prop where
  inner : ∀ x y, ⟪φ x,φ y⟫_ℂ = overlap S x y
  total : Dense (Submodule.span ℂ (Set.range φ) : Set E)

lemma single_form (S : Data) (x y : History) :
    form S (Finsupp.single x 1) (Finsupp.single y 1) = overlap S x y := by
  simp [form,Finsupp.sum_single_index]

theorem Euclidean.hilbert (a : Euclidean S) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H),
      CompleteSpace H ∧ ∃ ψ : History → H, Represents S ψ := by
  letI : PreInnerProductSpace.Core ℂ Formal := a.space
  letI : SeminormedAddCommGroup Formal := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜:=ℂ)
  letI : InnerProductSpace ℂ Formal := InnerProductSpace.ofCore a.space
  let ψ : History → Completion Formal := fun x => Completion.coe' (Finsupp.single x (1:ℂ))
  refine ⟨Completion Formal,inferInstance,inferInstance,inferInstance,ψ,?_,?_⟩
  · intro x y
    exact (Completion.inner_coe (𝕜:=ℂ) (Finsupp.single x (1:ℂ)) (Finsupp.single y (1:ℂ))).trans
      (single_form S x y)
  refine Dense.mono ?_ (show Dense (Set.range (Completion.coe' (α:=Formal))) from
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

#print axioms Euclidean.nonnegative
#print axioms Euclidean.space
#print axioms single_form
#print axioms Euclidean.hilbert

end YMCS.Torus.WilsonLoop.Time
