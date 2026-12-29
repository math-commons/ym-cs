import CellBondJoin
import CellPairing
import CellFubini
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

namespace Gate
variable {W} (T : Gate W I)

variable [Group X] [MeasurableSpace X] [CompactSpace X] [CompactSpace G]
    [IsTopologicalGroup X] [IsTopologicalGroup G] [BorelSpace X] [BorelSpace G]
    [SecondCountableTopology X] [SecondCountableTopology G]
    {μ : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [μ.IsHaarMeasure] [ν.IsHaarMeasure]

theorem join {l : ℕ} (e : l = m+1+n) (f : Mask (Patch X G m)) (g : Mask (Patch X G n)) :
    T.value μ (concat e f g) = T.value μ g * T.value μ f := by
  let S : Mask ((Patch X G m × Patch X G n) × G) := (f.both g).pull measurable_fst
  let R := fun a : (Patch X G m × Patch X G n) × G =>
    T.spliceValue a.1.1 a.1.2 a.2
  have i : Integrable (fun z => S.f z • R z)
      (((base μ ν m).prod (base μ ν n)).prod ν) := S.int T.splice_cont
  rw [value,scatter (sew_law e) i]
  · rw [← T.mul_integral]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    change (∫ u, (f.both g).f z • T.spliceValue z.1 z.2 u ∂ν) = _
    rw [integral_smul,T.splice_average]
  · intro a
    rw [T.splice_formula e]
    rfl

end Gate

end Strip

end Bridge

end
end YMCS.Torus
