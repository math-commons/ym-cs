import DualTrial
/-!
# The reciprocal determinant comparison in independently chosen local gauges
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace LocalDet
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
open WilsonFree
variable {N : Shape}

open WilsonFree.Layers
open Vacuum (defect)
variable {U : Field N} {ε : ℝ}

def response (U : Field N) := ((dirac U)⁻¹)ᴴ
def output (U : Field N) := response U * dual N

lemma response_gauge (U : Field N) (g : Frames N) :
    response (Torus.rotate g U) =
      Torus.diagonal g * response U * Torus.diagonal g⁻¹ := by
  unfold response
  have p (a : Frames N) : (Torus.diagonal a)⁻¹ = Torus.diagonal a⁻¹ :=
    Matrix.inv_eq_right_inv (diagonal_inverse _)
  rw [dirac_rotated,Matrix.mul_inv_rev,Matrix.mul_inv_rev,p,p,inv_inv,
    conjTranspose_mul,conjTranspose_mul,diagonal_star,diagonal_star,inv_inv]

lemma response_norm (h : Cap (1/30) U) : ‖response U‖ ≤ √2 := by
  rw [response,← star_eq_conjTranspose,norm_star]
  exact inverse_norm h

lemma response_cancel (h : Cap (1/30) U) :
    response U * (dirac U)ᴴ = 1 := by
  rw [response,← conjTranspose_mul,Matrix.mul_nonsing_inv _ (cap_unit h),conjTranspose_one]

lemma output_weight (U : Field N) (g : Site N → Frames N) (j : State N) :
    weight (response U * counter g) j =
      weight (output (Torus.rotate (g j.1) U)) j := by
  rw [output,response_gauge,Matrix.mul_assoc,Matrix.mul_assoc,same_weight]
  apply sum_congr rfl
  intro i _
  rw [mul_apply,mul_apply]
  rfl

def reverseRatio (U : Field N) := ‖(dirac (1:Field N)).det‖^2 / ‖(dirac U).det‖^2

theorem counter_ratio (a : Cap (1/30) U) {g : Site N → Frames N} (h : ∀ x, g x x = 1) :
    ‖(response U * counter g).det‖^2 / ‖(dirac (1:Field N)).det‖^2 = reverseRatio U := by
  have e := congrArg (fun M : Kernel N => ‖M.det‖) (response_cancel a)
  simp only [det_mul,det_conjTranspose,norm_mul,norm_star,det_one,norm_one] at e
  have v : 0 < ‖(dirac U).det‖ := norm_pos_iff.mpr (cap_unit a).ne_zero
  have z := norm_pos_iff.mpr (det_ne N)
  rw [det_mul,norm_mul,counter_det h,dual_det,reverseRatio,
    div_eq_div_iff (by positivity) (by positivity)]
  calc
    _ = (‖(response U).det‖ * ‖(dirac U).det‖)^2 * (‖(dirac (1:Field N)).det‖^2)^2 := by ring
    _ = _ := by rw [e]; ring

end LocalDet

#print axioms LocalDet.response_gauge
#print axioms LocalDet.response_norm
#print axioms LocalDet.response_cancel
#print axioms LocalDet.output_weight
#print axioms LocalDet.counter_ratio

end FiveBox
end YMCS.Marked.FiniteLevel
