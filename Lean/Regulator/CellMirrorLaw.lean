import CellInversion
import CellMirror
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


variable [Group X] [MeasurableSpace X] [CompactSpace X] [CompactSpace G]
    [IsTopologicalGroup X] [IsTopologicalGroup G] [BorelSpace X] [BorelSpace G]
    [SecondCountableTopology X] [SecondCountableTopology G]
    {μ : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [μ.IsHaarMeasure] [ν.IsHaarMeasure]

lemma mirror_law : MeasurePreserving mirror (base μ ν n) (base μ ν n) := by
  let α := Measure.pi (fun _ : Fin (n+1) => μ)
  let β := Measure.pi (fun _ : Fin n => ν)
  have x : MeasurePreserving (fun a i => a (Fin.rev i)) α α :=
    preserve (by fun_prop) rfl (fun _ _ => rfl)
      (fun b => ⟨fun i => b i.rev,by ext; simp⟩)
  have v : MeasurePreserving (fun a i => a (Fin.rev i)) β β :=
    preserve (by fun_prop) rfl (fun _ _ => rfl)
      (fun b => ⟨fun i => b i.rev,by ext; simp⟩)
  have i : MeasurePreserving (fun z => z⁻¹) β β := inverse_law
  exact x.prod (i.comp v)

omit [CompactSpace X] [CompactSpace G] [IsTopologicalGroup X] [Group X]
    [TopologicalSpace X] [BorelSpace X] [SecondCountableTopology X] [SecondCountableTopology G] in
lemma mirror_meas : Measurable (mirror (X := X) (G := G) (n := n)) := by
  unfold mirror
  fun_prop

end Strip

end Bridge

end
end YMCS.Torus
