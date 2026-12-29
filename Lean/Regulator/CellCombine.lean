import CellQuadratic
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

open Strip
variable {D A : Type} [MeasurableSpace D] [MeasurableSpace A]
    {μ : Measure D} {H : D → ℂ} {u v : D → A}

theorem combined (h : Integrable H μ) (a : Measurable u) (d : Measurable v)
    (f : S → Mask A) (z : S → ℂ) :
    (∫ x, H x * mixture f z (u x) * conj (mixture f z (v x)) ∂μ) =
      ∑ i, ∑ j, z i * conj (z j) *
        ∫ x, H x * ↑((f i).f (u x)) * ↑((f j).f (v x)) ∂μ := by
  let g := fun i j x => z i * conj (z j) * (H x * ↑((f i).f (u x)) * ↑((f j).f (v x)))
  have t (i j : S) : Integrable (g i j) μ :=
    (integrates (integrates h a (f i)) d (f j)).const_mul _
  have e (x : D) : H x * mixture f z (u x) * conj (mixture f z (v x)) =
      ∑ i, ∑ j, g i j x := by
    simp only [mixture,map_sum,map_mul,Complex.conj_ofReal,Finset.mul_sum,Finset.sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold g; ring
  simp_rw [e]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => t i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => t i j)]
  exact sum_congr rfl fun _ _ => integral_const_mul _ _

end Bridge

end
end YMCS.Torus
