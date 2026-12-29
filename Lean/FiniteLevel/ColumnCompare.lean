import ColumnFrames
/-!
# Reduce the determinant bound to single locally rotated column errors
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

def pulse (a : SU) (U : Field N) := rotate (fun _ => a) U

def ratio (U : Field N) : ℝ := ‖(dirac U).det‖^2 / ‖(dirac (1:Field N)).det‖^2

lemma ratio_pos (U : Field N) : 0 ≤ ratio U := by unfold ratio; positivity

lemma gauge_det (U : Field N) (g : Frames N) :
    (dirac (rotate g U)).det = (dirac U).det := by
  rw [dirac_rotated,det_mul,det_mul,mul_right_comm,← det_mul,diagonal_inverse,
    det_one,one_mul]

lemma trial_weight (U : Field N) (g : Site N → Frames N) (j : State N) :
    weight (dirac U * trial g) j =
      weight (dirac (rotate (g j.1) U) * basis N) j := by
  rw [dirac_rotated,Matrix.mul_assoc,Matrix.mul_assoc,same_weight]
  apply sum_congr rfl
  intro i _
  rw [mul_apply,mul_apply]
  rfl

def amount (U : Field N) (j : State N) :=
  loss (dirac U * basis N) j

theorem compare (U : Field N) {g : Site N → Frames N} (h : ∀ x, g x x = 1) :
    ratio U ≤ exp (∑ j : State N, amount (rotate (g j.1) U) j) := by
  have u := relative (dirac U * trial g)
  rw [det_mul,trial_det h,mul_one] at u
  refine u.trans (Real.exp_le_exp.mpr (sum_le_sum ?_))
  intro j _
  rw [loss,trial_weight]
  exact le_rfl

lemma pulse_swap (U : Field N) (g : Frames N) (a : SU) :
    rotate (fun x => a * g x * a⁻¹) (pulse a U) = pulse a (rotate g U) := by
  funext p
  simp only [pulse,rotate]
  group

theorem conjugate_compare (U : Field N) {g : Site N → Frames N} (h : ∀ x, g x x = 1)
    (a : SU) : ratio U ≤ exp (∑ j : State N, amount (pulse a (rotate (g j.1) U)) j) := by
  have v := compare (pulse a U) (g:=fun x y => a * g x y * a⁻¹) (by intro x; simp [h])
  simp_rw [pulse_swap] at v
  unfold ratio at *
  rwa [show (dirac (pulse a U)).det = (dirac U).det from gauge_det _ _] at v

end LocalDet

#print axioms LocalDet.ratio_pos
#print axioms LocalDet.gauge_det
#print axioms LocalDet.trial_weight
#print axioms LocalDet.compare
#print axioms LocalDet.pulse_swap
#print axioms LocalDet.conjugate_compare

end FiveBox
end YMCS.Marked.FiniteLevel
