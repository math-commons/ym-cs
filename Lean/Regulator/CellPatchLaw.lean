import CellSeparate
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

abbrev base (μ : Measure X) (ν : Measure G) (n : ℕ) : Measure (Patch X G n) :=
  (Measure.pi (fun _ : Fin (n+1) => μ)).prod (Measure.pi (fun _ : Fin n => ν))
abbrev periodic (μ : Measure X) (ν : Measure G) (n : ℕ) : Measure (Orbit X G n) :=
  (Measure.pi (fun _ : Fin (n+1) => μ)).prod (Measure.pi (fun _ : Fin (n+1) => ν))

lemma sew_law {l : ℕ} (e : l = m+1+n) :
    MeasurePreserving (separate e) (base μ ν l)
      (((base μ ν m).prod (base μ ν n)).prod ν) := by
  haveI : (base μ ν m).IsHaarMeasure := by infer_instance
  haveI : (base μ ν n).IsHaarMeasure := by infer_instance
  haveI : ((base μ ν m).prod (base μ ν n)).IsHaarMeasure := by infer_instance
  haveI : (((base μ ν m).prod (base μ ν n)).prod ν).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  exact preserve (separate_cont e) rfl (fun _ _ => rfl) (onto e)

lemma cycle_law : MeasurePreserving (fun a : Orbit X G n => (openAt a,lastBond a))
    (periodic μ ν n) ((base μ ν n).prod ν) :=
  by
  haveI : (base μ ν n).IsHaarMeasure := by infer_instance
  haveI : ((base μ ν n).prod ν).IsHaarMeasure := by infer_instance
  exact preserve split_cont rfl (fun _ _ => rfl)
    (fun ⟨a,g⟩ => ⟨closeAt a g,Prod.ext (open_close _ _) (last_close _ _)⟩)

lemma single_law : MeasurePreserving (fst (n := 0)) (base μ ν 0) μ := by
  refine preserve ((continuous_apply _).comp continuous_fst) rfl (fun _ _ => rfl) ?_
  exact fun x => ⟨(fun _ => x,fun _ => 1),rfl⟩

end Strip

end Bridge

end
end YMCS.Torus
