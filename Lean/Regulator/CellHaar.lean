import CellLoop
import Mathlib.MeasureTheory.Measure.Haar.Unique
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

/-- Reblocking uses only normalized Haar products. The map need
not be injective, which also covers discarding unused bonds. -/
lemma preserve {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [CompactSpace G] [CompactSpace H]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure G} {ν : Measure H} [μ.IsHaarMeasure] [ν.IsHaarMeasure]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : G → H} (c : Continuous f) (one : f 1 = 1) (mul : ∀ a b, f (a*b) = f a * f b)
    (s : Function.Surjective f) : MeasurePreserving f μ ν :=
  MonoidHom.measurePreserving (f := ⟨⟨f,one⟩,mul⟩) c s (by simp)

end Bridge

end
end YMCS.Torus
