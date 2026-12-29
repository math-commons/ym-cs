import CellCrossMean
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
variable {H : Type} [MeasurableSpace H] {ξ : Measure H} {F : H → Mat I}
    [DecidableEq I]

lemma mean_zero (h : Integrable F ξ) (U : Mat I) (a : ∀ x y, F x * U * F y = 0) :
    (∫ x, F x ∂ξ) * U * (∫ x, F x ∂ξ) = 0 := by
  have t (x : H) : F x * U * (∫ y, F y ∂ξ) = 0 := by
    simpa only [Matrix.mul_one,a,integral_zero] using (mean_sandwich h (F x * U) 1).symm
  have z := (mean_sandwich h 1 (U * (∫ y, F y ∂ξ))).symm
  simpa only [Matrix.one_mul,← Matrix.mul_assoc,t,integral_zero] using z

omit [DecidableEq I] in
lemma through (U : Mat I) (A B : Matrix I J ℂ) (M N : Mat J)
    (h : Aᴴ * U * B = 0) : A * M * Aᴴ * U * (B * N * Bᴴ) = 0 := by
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc (Aᴴ * U) B,
    h,Matrix.zero_mul,Matrix.mul_zero]

end Strip

end Bridge

end
end YMCS.Torus
