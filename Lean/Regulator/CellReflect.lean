import CellMirrorLaw
import CellPowers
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

def reverse (f : Mask (Patch X G n)) := f.pull mirror_meas

omit [MeasurableSpace X] [CompactSpace X] [CompactSpace G] [IsTopologicalGroup X]
    [IsTopologicalGroup G] [BorelSpace X] [BorelSpace G] [SecondCountableTopology X]
    [SecondCountableTopology G] [IsProbabilityMeasure ν] [ν.IsHaarMeasure] in
lemma reverse_sealed (a : Patch X G n) : T.sealed (mirror a) = (T.sealed a)ᴴ := by
  rw [sealed,sealed,mirror_core,(backwards a).1,(backwards a).2,conjTranspose_mul,
    conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem reverse_value (f : Mask (Patch X G n)) :
    T.value μ (reverse f) = (T.value μ f)ᴴ := by
  let p : Patch X G n ≃ᵐ Patch X G n :=
    ⟨⟨mirror,mirror,twice,twice⟩,mirror_meas,mirror_meas⟩
  have e : MeasurePreserving p (base μ ν n) (base μ ν n) := mirror_law
  have c := T.integrable (μ := μ) f
  have g : Integrable (fun a => (f.f a • T.sealed a)ᴴ) (base μ ν n) := by
    simp only [conjTranspose_smul,star_trivial]
    exact f.int T.sealed_cont.matrix_conjTranspose
  rw [value,value,← mean_adj c g,← e.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  change f.f (mirror (mirror a)) • T.sealed (mirror a) = (f.f a • T.sealed a)ᴴ
  rw [twice,T.reverse_sealed,conjTranspose_smul,star_trivial]

end Gate

end Strip

end Bridge

end
end YMCS.Torus
