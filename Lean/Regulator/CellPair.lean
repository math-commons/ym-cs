import CellSeal
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

namespace Strip
open WilsonSlice TimeCycle
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G]
  [Group G] [MeasurableSpace G] {ν : Measure G} {m n : ℕ}
  (W : Open X G J ν)


open scoped Matrix.Norms.Operator
attribute [local instance] mENorm
lemma matrix_pair {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {α : Measure A} {β : Measure B} [SFinite α] [SFinite β]
    {F : A → Mat I} {H : B → Mat I}
    (c : Integrable F α) (d : Integrable H β)
    (p : Integrable (fun z : A × B => H z.2 * F z.1) (α.prod β)) :
    (∫ z : A × B, H z.2 * F z.1 ∂α.prod β) = (∫ b, H b ∂β) * ∫ a, F a ∂α := by
  have w (a : A) : (∫ b, H b * F a ∂β) = (∫ b, H b ∂β) * F a := by
    let L : Mat I →ₗ[ℝ] Mat I :=
      { toFun := fun x => x * F a
        map_add' := by intros; simp [Matrix.add_mul]
        map_smul' := by intros; simp }
    exact L.toContinuousLinearMap.integral_comp_comm d
  let R : Mat I →ₗ[ℝ] Mat I :=
    { toFun := fun x => (∫ b, H b ∂β) * x
      map_add' := by intros; simp [Matrix.mul_add]
      map_smul' := by intros; simp }
  refine (integral_prod _ p).trans ?_
  exact (integral_congr_ae (Filter.Eventually.of_forall w)).trans
    (R.toContinuousLinearMap.integral_comp_comm c)

end Strip

end Bridge

end
end YMCS.Torus
