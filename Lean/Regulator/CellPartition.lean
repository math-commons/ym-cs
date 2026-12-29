import CellSignedTrace
import CellZLimit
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

open WilsonSlice TimeCycle
open scoped Kronecker

namespace Plane
open Vacuum.Forest.Coupling
variable {N : Shape} {n j r : ℕ} {β : ℝ} {F : AllMat (Row N) → Mat J}

open Filter

theorem natural_lower (p : 0 ≤ β) (r : ℕ) (N : Shape) :
    Z N β r = ↑(Z N β r).re ∧ sliceCost β N ^ (N 2).val ≤ (Z N β r).re := by
  have a := charge_limit p r N
  have g := Complex.continuous_re.continuousAt.tendsto.comp a
  constructor
  · refine tendsto_nhds_unique a ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      g).congr ?_)
    intro j
    obtain ⟨z,u,_⟩ := trace_lower p j r N
    simp only [Function.comp_apply,u,Complex.ofReal_re]
  refine ge_of_tendsto g (Eventually.of_forall fun j => ?_)
  obtain ⟨z,u,w⟩ := trace_lower p j r N
  simpa only [Function.comp_apply,u,Complex.ofReal_re] using w

theorem charge_sign (N : Shape) (β : ℝ) (k : ℤ) :
    Z N β k = if k < 0 then conj (Z N β (k.natAbs : ℤ)) else Z N β (k.natAbs : ℤ) := by
  by_cases q : k < 0
  · rw [if_pos q,Z,Z,← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only [density,determinant,if_pos q,if_neg (not_lt.mpr (Int.natCast_nonneg k.natAbs)),
      Int.natAbs_natCast,map_mul,map_pow,Complex.conj_ofReal]
    rfl
  rw [if_neg q,Int.natCast_natAbs,abs_of_nonneg (le_of_not_gt q)]

theorem partition_lower (p : 0 ≤ β) (N : Shape) (k : ℤ) :
    Z N β k = ↑(Z N β k).re ∧ sliceCost β N ^ (N 2).val ≤ (Z N β k).re := by
  obtain ⟨a,b⟩ := natural_lower p k.natAbs N
  rw [charge_sign N β k]
  split
  · rw [Complex.conj_re]
    exact ⟨by rw [a,Complex.conj_ofReal,Complex.ofReal_re],b⟩
  exact ⟨a,b⟩

end Plane

end Bridge

end
end YMCS.Torus
