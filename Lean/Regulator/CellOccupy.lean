import CellPairs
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

variable [DecidableEq I] {r : ℕ}

theorem occupy (f : Mask (Patch X G r)) (h : r < n) :
    trace (T.value μ f * (T.heat μ)^(n-r)) =
    ∫ a : Orbit X G n, f.f (crop r (openAt a) 0) • W.walk a.1 a.2 ∂periodic μ ν n := by
  let k := n-r-1
  have e : n = r+1+k := by omega
  have c := T.cyclic (μ := μ) (concat e f .empty)
  rw [T.join,T.powers,trace_mul_comm] at c
  rw [show n-r=k+1 by omega,c]
  simp only [concat_eq,match_left,Mask.empty,mul_one]

theorem alternating (f : Mask (Patch X G r)) {i : ℕ} (hi : 0 < i)
    (hn : n+1 = 2*i*(r+1)) :
    trace (((T.value μ f)ᴴ * T.value μ f)^i) =
    ∫ a : Orbit X G n, (∏ j ∈ range i, piece f (openAt a) j) •
      W.walk a.1 a.2 ∂periodic μ ν n := by
  obtain ⟨g,u,v⟩ := T.pairs (μ := μ) f i n hi hn
  rw [← u,T.cyclic]
  simp only [v]

end Gate

end Strip

end Bridge

end
end YMCS.Torus
