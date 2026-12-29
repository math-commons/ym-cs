import CellConcat
import CellPair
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

variable {μ : Measure X}

variable [BorelSpace X] [BorelSpace G] [CompactSpace X] [CompactSpace G]
  [SecondCountableTopology X] [SecondCountableTopology G]
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma mul_integral (f : Mask (Patch X G m)) (g : Mask (Patch X G n)) :
    (∫ z : Patch X G m × Patch X G n, (f.both g).f z • (T.sealed z.2 * T.sealed z.1)
      ∂(base μ ν m).prod (base μ ν n)) = T.value μ g * T.value μ f := by
  have e (z : Patch X G m × Patch X G n) :
      (f.both g).f z • (T.sealed z.2 * T.sealed z.1) =
      (g.f z.2 • T.sealed z.2) * (f.f z.1 • T.sealed z.1) := by
    simp only [Mask.both,Mask.pull,Mask.mul,smul_mul_assoc,mul_smul_comm,smul_smul]
  simp_rw [e]
  apply matrix_pair (T.integrable f) (T.integrable g)
  simp_rw [← e]
  exact (f.both g).int ((T.sealed_cont.comp continuous_snd).matrix_mul
    (T.sealed_cont.comp continuous_fst))

end Gate

end Strip

end Bridge

end
end YMCS.Torus
