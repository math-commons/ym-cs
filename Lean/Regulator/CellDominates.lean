import CellJensen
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

lemma compressed (F : Frame A) {U : WilsonSlice.Mat I} (h : A * U * A = 0) (i : I)
    (a : F.e i ≠ 0) : (F.Uᴴ * U * F.U) i i = 0 := by
  have e : StripPrice.Cut.diag F.e * (F.Uᴴ * U * F.U) * StripPrice.Cut.diag F.e = 0 := by
    rw [← F.read]
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc F.U F.Uᴴ,F.right,Matrix.one_mul]
    rw [← Matrix.mul_assoc U,← Matrix.mul_assoc A,← Matrix.mul_assoc A U A,h]
    simp
  have z := congrArg (fun V => V i i) e
  simp only [StripPrice.Cut.diag,mul_diagonal,diagonal_mul,Matrix.zero_apply,mul_eq_zero,
    Complex.ofReal_eq_zero,a,false_or,or_false] at z
  exact z

theorem power_dominates (d : A.PosSemidef) (t : T.PosSemidef) (h : A * (T-A) * A = 0)
    (n : ℕ) : (A^n).trace.re ≤ (T^n).trace.re := by
  let F := frame d
  have a (i : I) : F.e i ≤ ((F.Uᴴ * T * F.U) i i).re := by
    by_cases v : F.e i = 0
    · rw [v]
      exact (Complex.nonneg_iff.mp
        ((t.conjTranspose_mul_mul_same F.U).diag_nonneg)).1
    have g := compressed F h i v
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply,F.read,StripPrice.Cut.diag,
      diagonal_apply_eq,sub_eq_zero] at g
    rw [g,Complex.ofReal_re]
  have y : trace (F.Uᴴ * T^n * F.U) = trace (T^n) := by
    rw [trace_mul_cycle,F.right,Matrix.one_mul]
  rw [F.trace n,Complex.ofReal_re,← y,trace,Complex.re_sum]
  exact sum_le_sum fun i _ => (pow_le_pow_left₀ (F.nn i) (a i) n).trans
    (rayleigh_jensen (frame t) F.U i F.left n)

end Bridge

end
end YMCS.Torus
