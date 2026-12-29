import CellLoop
import CellFubini
import Mathlib.MeasureTheory.Group.Prod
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


omit [TopologicalSpace G] in
/-- For noncommutative Haar probability the inverse has the same
law, by exchanging two independent variables in x⁻¹y. -/
lemma inverse_law [MeasurableMul₂ G] [MeasurableInv G] [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] : MeasurePreserving (fun x : G => x⁻¹) ν ν := by
  have a : MeasurePreserving (fun z : G × G => z.1⁻¹*z.2) (ν.prod ν) ν :=
    measurePreserving_snd.comp (measurePreserving_prod_inv_mul ν ν)
  have b : MeasurePreserving (fun z : G × G => (z.1⁻¹*z.2)⁻¹) (ν.prod ν) ν := by
    simp only [_root_.mul_inv_rev,inv_inv]
    exact a.comp Measure.measurePreserving_swap
  refine ⟨measurable_inv,?_⟩
  calc
    _ = Measure.map (fun x : G => x⁻¹) (Measure.map (fun z : G × G => z.1⁻¹*z.2)
        (ν.prod ν)) := by rw [a.map_eq]
    _ = _ := (Measure.map_map measurable_inv a.measurable).trans b.map_eq

end Strip

end Bridge

end
end YMCS.Torus
