import CellLoop
import StripFrame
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
variable [DecidableEq I] {T : WilsonSlice.Mat I} (U : Matrix I J ℂ) (b : J)

omit [Fintype J] in
lemma rayleigh_diagonal (e : I → ℝ) :
    (Uᴴ * StripPrice.Cut.diag e * U) b b = ↑(∑ i, ‖U i b‖^2 * e i) := by
  rw [mul_apply,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [StripPrice.Cut.diag,mul_diagonal,conjTranspose_apply,Complex.star_def,Complex.ofReal_mul,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  ring

omit [Fintype J] in
lemma rayleigh_split (F : Frame T) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧
      (Uᴴ * U) b b = ↑(∑ i, w i) ∧ (Uᴴ * T * U) b b = ↑(∑ i, w i * F.e i) := by
  let V := F.Uᴴ * U
  refine ⟨fun i => ‖V i b‖^2,fun _ => sq_nonneg _,?_,?_⟩
  · have q := rayleigh_diagonal V b (fun _ => 1)
    simp only [V,StripPrice.Cut.diag,Complex.ofReal_one,diagonal_one,Matrix.mul_one,mul_one,
      conjTranspose_mul,conjTranspose_conjTranspose] at q
    rw [Matrix.mul_assoc,← Matrix.mul_assoc F.U F.Uᴴ,F.right,Matrix.one_mul] at q
    exact q
  · have q := rayleigh_diagonal V b F.e
    conv_lhs => pattern T; rw [F.split]
    simpa only [V,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] using q

end Bridge

end
end YMCS.Torus
