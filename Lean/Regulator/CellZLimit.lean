import CellSignedLaw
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

lemma charge_limit (p : 0 ≤ β) (r : ℕ) (N : Shape) :
    Tendsto (fun j => ∫ U : Field N, charge β j r U ∂prior N) atTop (𝓝 (Z N β r)) := by
  apply tendsto_integral_of_dominated_convergence
    (bound := fun U : Field N => ‖(dirac U).det ^ r‖)
  · intro j
    exact ((Complex.continuous_ofReal.comp (polynomial_cont _ _)).mul
      (dirac_continuous.matrix_det.pow r)).aestronglyMeasurable
  · exact (dirac_continuous.matrix_det.pow r).norm.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  · intro i
    filter_upwards with U
    rw [charge,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (polynomial_pos p i U).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (polynomial_bound p i U)
  filter_upwards with U
  simp only [density,determinant,Int.natAbs_natCast,charge]
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (polynomial_limit β U)).mul_const _

end Plane

end Bridge

end
end YMCS.Torus
