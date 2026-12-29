import CellSeal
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

variable [Group X] [MeasurableSpace X]


variable [BorelSpace X] [BorelSpace G] [CompactSpace X] [CompactSpace G]
  [SecondCountableTopology X] [SecondCountableTopology G]
  [IsProbabilityMeasure ν]

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X]
    [SecondCountableTopology G] in
lemma end_mean (a : Patch X G n) :
    (∫ g, trace (W.P (fst a) (lst a) g * core W a) ∂ν) = trace (T.sealed a) := by
  have c : Continuous (W.P (fst a) (lst a)) := W.p.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have i := mean_sandwich (c.integrable_of_hasCompactSupport
    (μ := ν) (.of_compactSpace _)) (1 : Mat J) (core W a)
  simp only [Matrix.one_mul,T.bond_mean] at i
  have u := (c.matrix_mul (continuous_const (y := core W a))).integrable_of_hasCompactSupport
    (μ := ν) (.of_compactSpace _)
  rw [← mean_trace u,i,Matrix.mul_assoc,sealed,trace_mul_comm]

end Gate

end Strip

end Bridge

end
end YMCS.Torus
