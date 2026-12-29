import CellMask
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

def sealed (a : Patch X G n) : Mat I :=
  T.Q (lst a) * core W a * (T.Q (fst a))ᴴ

omit [MeasurableSpace X] in
lemma sealed_cont : Continuous (T.sealed (n := n)) :=
  ((T.cont.comp ((continuous_apply _).comp continuous_fst)).matrix_mul
    (core_cont W)).matrix_mul
    (T.cont.comp ((continuous_apply _).comp continuous_fst)).matrix_conjTranspose

def value (μ : Measure X) (f : Mask (Patch X G n)) : Mat I :=
  ∫ a, f.f a • T.sealed a ∂base μ ν n

def heat (μ : Measure X) := T.value (n := 0) μ .empty

variable {μ : Measure X}

variable [BorelSpace X] [BorelSpace G] [CompactSpace X] [CompactSpace G]
  [SecondCountableTopology X] [SecondCountableTopology G]
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma integrable (f : Mask (Patch X G n)) :
    Integrable (fun a => f.f a • T.sealed a) (base μ ν n) := f.int T.sealed_cont

lemma positive : (T.heat μ).PosSemidef := by
  refine mean_pos (T.integrable Mask.empty) fun a => ?_
  simp only [Mask.empty,one_smul,sealed,core,chain,read_eq _ 0 (by decide : 0 < 1)]
  exact (W.positive _).mul_mul_conjTranspose_same _

omit [Group X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [SecondCountableTopology X] [SecondCountableTopology G] in
lemma bond_mean (y x : X) : (∫ g, W.P y x g ∂ν) = (T.Q y)ᴴ * T.Q x := by
  have c : Continuous (W.P y x) := W.p.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  ext i j
  rw [mean_entry (c.integrable_of_hasCompactSupport (.of_compactSpace _)),T.eqn]

end Gate

end Strip

end Bridge

end
end YMCS.Torus
