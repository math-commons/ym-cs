import CellRayleigh
import Mathlib.Analysis.Convex.Jensen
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

open YMCS.StripPrice.Cut
variable [DecidableEq I] {T A : WilsonSlice.Mat I}

lemma rayleigh_power (F : Frame T) (U : WilsonSlice.Mat I) (b : I) (n : ℕ) :
    ((Uᴴ * T^n * U) b b).re =
      ∑ i, ‖(F.Uᴴ * U) i b‖^2 * F.e i^n := by
  have q := rayleigh_diagonal (F.Uᴴ * U) b (fun i => F.e i^n)
  conv_lhs => pattern T ^ n; rw [F.pow n]
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
    Complex.ofReal_re] using congrArg Complex.re q

lemma rayleigh_jensen (F : Frame T) (U : WilsonSlice.Mat I) (b : I)
    (u : Uᴴ * U = 1) (n : ℕ) :
    ((Uᴴ * T * U) b b).re ^ n ≤ ((Uᴴ * T^n * U) b b).re := by
  have q := rayleigh_power F U b 0
  simp only [pow_zero,u,Matrix.one_apply_eq,Complex.one_re,mul_one] at q
  have g := rayleigh_power F U b 1
  simp only [pow_one] at g
  rw [g,rayleigh_power F U b n]
  exact (convexOn_pow (𝕜 := ℝ) n).map_sum_le
    (fun i _ => sq_nonneg _) q.symm (fun i _ => F.nn i)

end Bridge

end
end YMCS.Torus
