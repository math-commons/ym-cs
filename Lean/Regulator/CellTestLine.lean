import CellColumn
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

namespace Strip
open scoped Matrix.Norms.Operator
attribute [local instance] mENorm
variable {H : Type} [MeasurableSpace H] {ξ : Measure H} [IsProbabilityMeasure ξ]
    {F : H → Mat I} {c : ℝ}

omit [Fintype J] in
theorem mean_lower (h : Integrable F ξ) (V : Matrix I J ℂ) (b : J)
    (a : ∀ x, c ≤ ((Vᴴ * F x * V) b b).re) :
    c ≤ ((Vᴴ * (∫ x, F x ∂ξ) * V) b b).re := by
  let L : Mat I →ₗ[ℝ] ℂ := {
    toFun A := (Vᴴ * A * V) b b
    map_add' := by intros; simp [Matrix.mul_add,Matrix.add_mul]
    map_smul' := by intros; simp }
  let R := Complex.reCLM.comp L.toContinuousLinearMap
  change c ≤ R (∫ x, F x ∂ξ)
  refine le_trans ?_ (R.integral_comp_comm h).le
  have g := integral_mono (integrable_const c) (R.integrable_comp h) a
  simpa using g
end Strip

end Bridge

end
end YMCS.Torus
