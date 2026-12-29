import CellClose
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

theorem cyclic (f : Mask (Patch X G n)) :
    trace (T.value μ f) =
    ∫ a : Orbit X G n, f.f (openAt a) • W.walk a.1 a.2 ∂periodic μ ν n := by
  let H : Patch X G n × G → ℂ :=
    fun z => trace (W.P (fst z.1) (lst z.1) z.2 * core W z.1)
  have g : Continuous H := by
    have u := core_cont (n := n) W
    have v := W.p
    unfold H fst lst
    fun_prop
  have i : Integrable (fun z => f.f z.1 • H z) ((base μ ν n).prod ν) :=
    (f.pull measurable_fst).int g
  rw [value,mean_trace (T.integrable f),scatter cycle_law i]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    dsimp only
    rw [trace_smul,integral_smul]
    exact congrArg (fun z : ℂ => f.f a • z) (T.end_mean a).symm
  intro a
  rw [orbit_walk]

end Gate

end Strip

end Bridge

end
end YMCS.Torus
