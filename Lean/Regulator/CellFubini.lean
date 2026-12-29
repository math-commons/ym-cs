import LatticeTrace
import Mathlib.MeasureTheory.Integral.Prod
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



lemma scatter {A B C E : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {α : Measure A} {β : Measure B} {γ : Measure C} [SFinite β] [SFinite γ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : A → B × C}
    (h : MeasurePreserving p α (β.prod γ)) {f : A → E} {F : B × C → E}
    (c : Integrable F (β.prod γ)) (q : ∀ a, f a = F (p a)) :
    (∫ a, f a ∂α) = ∫ b, ∫ d, F (b,d) ∂γ ∂β := by
  calc
    _ = ∫ a, F (p a) ∂α := integral_congr_ae (Filter.Eventually.of_forall q)
    _ = ∫ b, F b ∂Measure.map p α := by
      have u : AEStronglyMeasurable F (Measure.map p α) := by
        rw [h.map_eq]
        exact c.aestronglyMeasurable
      exact (integral_map h.measurable.aemeasurable u).symm
    _ = ∫ b, F b ∂β.prod γ := by rw [h.map_eq]
    _ = _ := integral_prod F c

end Strip
end Bridge
end
end YMCS.Torus
