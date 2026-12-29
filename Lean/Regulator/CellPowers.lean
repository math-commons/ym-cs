import CellJoin
import CellRead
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

omit [CompactSpace X] [CompactSpace G] [IsTopologicalGroup X] [IsTopologicalGroup G]
    [BorelSpace X] [BorelSpace G] [SecondCountableTopology X] [SecondCountableTopology G]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.IsHaarMeasure] [ν.IsHaarMeasure] in
lemma equal {f g : Mask (Patch X G n)} (h : ∀ a, f.f a = g.f a) :
    T.value μ f = T.value μ g := by
  simp only [value,funext h]

variable [DecidableEq I]
theorem powers (n : ℕ) : T.value μ (n := n) .empty = (T.heat μ)^(n+1) := by
  induction n with
  | zero => rw [pow_one,heat]
  | succ n ih =>
    have e : n+1 = n+1+0 := rfl
    rw [pow_succ',← ih,show T.heat μ = T.value μ (n := 0) .empty from rfl,← T.join e Mask.empty Mask.empty]
    apply T.equal
    intro a
    simp only [concat_eq,Mask.empty,one_mul]

theorem trace_powers (n : ℕ) :
    trace ((T.heat μ)^(n+1)) =
    ∫ a : Orbit X G n, W.walk a.1 a.2 ∂periodic μ ν n := by
  rw [← T.powers n,T.cyclic]
  simp only [Mask.empty, one_smul]

end Gate

end Strip

end Bridge

end
end YMCS.Torus
