import CellPlanes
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

open Filter Strip
variable (w : Across N r)

lemma gram_limit (p : 0 ≤ β) (a : ℕ) {f : Interior N r → ℂ} {c : ℝ}
    (m : Measurable f) (v : ∀ x, ‖f x‖ ≤ c) :
    Tendsto (fun j => ∫ U, charge β j a U * f (w.near U) * conj (f (w.far U)) ∂prior N)
      atTop (𝓝 (∫ U, density β (a:ℤ) U * f (w.near U) * conj (f (w.far U)) ∂prior N)) := by
  apply tendsto_integral_of_dominated_convergence
    (bound := fun U : Field N => ‖(dirac U).det ^ a‖ * c * c)
  · intro j
    have g : Continuous (charge (N := N) β j a) :=
      (Complex.continuous_ofReal.comp (polynomial_cont _ _)).mul
        (dirac_continuous.matrix_det.pow a)
    exact ((g.measurable.mul (m.comp (w.left))).mul
      (Complex.continuous_conj.measurable.comp (m.comp (w.right)))).aestronglyMeasurable
  · exact (((dirac_continuous.matrix_det.pow a).norm.mul_const c).mul_const c).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  · intro i
    filter_upwards with U
    simp only [charge,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (polynomial_pos p i U).le]
    have u := (norm_nonneg _).trans (v (w.near U))
    gcongr
    · exact mul_le_of_le_one_left (norm_nonneg _) (polynomial_bound p i U)
    · exact v _
    · exact v _
  filter_upwards with U
  simp only [density,determinant,Int.natAbs_natCast,charge]
  exact (((Complex.continuous_ofReal.continuousAt.tendsto.comp
    (polynomial_limit β U)).mul_const _).mul_const _).mul_const _

end Plane

end Bridge

end
end YMCS.Torus
