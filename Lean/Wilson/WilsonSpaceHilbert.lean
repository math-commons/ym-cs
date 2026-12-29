import WilsonSpaceLabels
/-!
# Hilbert completion of centered states labeled by square and complex thermal position
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked
variable {W : ℕ → ℕ → ℝ → ℂ}
  (g : JointPositive W) (c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1))



abbrev Formal := Point →₀ ℂ

def form (W : ℕ → ℕ → ℝ → ℂ) (g : JointPositive W)
    (c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1)) (f h : Formal) :=
  f.sum fun x z => h.sum fun y w => conj z * w * pair W g c x y

lemma nonnegative (f : Formal) : 0 ≤ form W g c f f := by
  have h := positive g c (fun i : f.support => i.val) (fun i => f i.val)
  unfold form
  rw [Finsupp.sum_comm]
  refine h.trans_eq ?_
  let k := fun x y => conj (f y) * f x * pair W g c y x
  calc
    _ = ∑ i : f.support, ∑ j : f.support, k i.val j.val :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold k; ring
    _ = ∑ i ∈ f.support, ∑ j ∈ f.support, k i j := by
      have d (i) : ∑ j : f.support, k i j.val = ∑ j ∈ f.support, k i j :=
        sum_attach _ _
      simp only [d]
      exact sum_attach f.support (fun i => ∑ j ∈ f.support, k i j)
    _ = _ := rfl

abbrev space : PreInnerProductSpace.Core ℂ Formal where
  inner := form W g c
  conj_inner_symm f h := by
    unfold form
    rw [Finsupp.sum_comm]
    simp only [map_finsuppSum,map_mul,starRingEnd_self_apply,← hermitian g c]
    simp only [mul_comm]
  add_left f h q := by
    unfold form
    rw [Finsupp.sum_add_index'] <;> simp [← Finsupp.sum_add,add_mul]
  smul_left f h q := by
    unfold form
    rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum,← mul_assoc]
  re_inner_nonneg f := (Complex.nonneg_iff.mp (nonnegative g c f)).1

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure Represents (W : ℕ → ℕ → ℝ → ℂ) (g : JointPositive W)
    (c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1)) (φ : Point → E) : Prop where
  inner : ∀ x y, ⟪φ x,φ y⟫_ℂ = pair W g c x y
  total : Dense (Submodule.span ℂ (Set.range φ) : Set E)

lemma single_form (W : ℕ → ℕ → ℝ → ℂ) (g : JointPositive W)
    (c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1)) (x y : Point) :
    form W g c (Finsupp.single x 1) (Finsupp.single y 1) = pair W g c x y := by
  simp [form,Finsupp.sum_single_index]

theorem hilbert :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H),
      CompleteSpace H ∧ ∃ ψ : Point → H, Represents W g c ψ := by
  letI : PreInnerProductSpace.Core ℂ Formal := (space g c)
  letI : SeminormedAddCommGroup Formal := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜:=ℂ)
  letI : InnerProductSpace ℂ Formal := InnerProductSpace.ofCore (space g c)
  let ψ : Point → Completion Formal := fun x => Completion.coe' (Finsupp.single x (1:ℂ))
  refine ⟨Completion Formal,inferInstance,inferInstance,inferInstance,ψ,?_,?_⟩
  · intro x y
    exact (Completion.inner_coe (𝕜:=ℂ) (Finsupp.single x (1:ℂ)) (Finsupp.single y (1:ℂ))).trans
      (single_form W g c x y)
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


#print axioms nonnegative
#print axioms space
#print axioms Represents
#print axioms single_form
#print axioms hilbert
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
