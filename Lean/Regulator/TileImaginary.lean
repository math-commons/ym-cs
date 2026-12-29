import SpectralRows
import FrameCoercive
import StencilBound
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace YMCS.Torus.Squares
noncomputable section
open Cells Prediction
variable {M N P : Shape} {b l : ℕ} {I J : Type}

open Vacuum Vacuum.Forest
variable {k : ℕ+} {A H τ ε δ : ℝ}

open scoped Matrix.Norms.L2Operator
open Matrix YMCS.LatticePaths
variable {a a' t u v r s z : ℝ} {c : Axis} {A B C D : SU}


def imag (c : Axis) : Block →ₗ[ℝ] ℝ where
  toFun X := (color X c).re
  map_add' A B := by unfold color; split_ifs <;> simp
  map_smul' a A := by unfold color; split_ifs <;> simp [Complex.real_smul]

lemma imag_one : imag c (1:Block) = 0 := by
  change (color (1:Block) c).re = _
  simp [color,one_apply]

lemma imag_inv (A : SU) : sinPart A⁻¹ c = - sinPart A c := by
  have p := congrArg (imag c) (trace_scalar A)
  rw [map_add,map_smul,imag_one,smul_zero] at p
  exact eq_neg_of_add_eq_zero_left p

lemma imag_le (c : Axis) (m : Block) : |imag c m| ≤ ‖m‖ := by
  change |(color m c).re| ≤ _
  unfold color
  split_ifs <;> rw [Complex.ofReal_re]
  · exact (Complex.abs_im_le_norm _).trans (YMCS.SpectralRows.entryBound ..)
  · exact (Complex.abs_re_le_norm _).trans (YMCS.SpectralRows.entryBound ..)
  · exact (Complex.abs_im_le_norm _).trans (YMCS.SpectralRows.entryBound ..)

theorem imag_product (A B C D : SU) (c : Axis) :
    |sinPart (A*C) c - sinPart (B*D) c -
      (sinPart A c - sinPart B c) - (sinPart C c - sinPart D c)| ≤
       op.d A B * op.d C 1 + op.d B 1 * op.d C D := by
  let X := (A.val-B.val)*(C.val-1)
  let Y := (B.val-1)*(C.val-D.val)
  have h : A.val*C.val - B.val*D.val - (A.val-B.val) - (C.val-D.val) = X+Y := by
    unfold X Y
    noncomm_ring
  change |imag c (A.val*C.val) - imag c (B.val*D.val) -
    (imag c A.val-imag c B.val) - (imag c C.val-imag c D.val)| ≤ _
  simp only [← map_sub]
  rw [h]
  exact (imag_le c _).trans ((norm_add_le _ _).trans
    (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)))

end
end YMCS.Torus.Squares
