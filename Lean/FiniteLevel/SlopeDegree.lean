import SlopeRead
/-!
# The south pole has one inverse image and its orientation is negative
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Terminal.Band

open Matrix YMCS.Torus
variable {a b c : ℝ} {x y z : Triple}


open Real

def columnMatrix (a : ℝ) (x y : Triple) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a,x 0,x 1,x 2; x 0,y 0,0,0; x 1,0,y 1,0; x 2,0,0,y 2]

set_option maxHeartbeats 600000 in
theorem jac_det (a : ℝ) (x y : Triple) :
    (columnMatrix a x y).det = jac a x y := by
  rw [Matrix.det_succ_row_zero]
  simp [jac,Fin.sum_univ_succ,Matrix.det_fin_three,columnMatrix,Fin.succAbove]
  ring

theorem south {q : Triple} (dom : ∀ i, |q i| ≤ π) :
    (even q < 0 ∧ sine q = 0) ↔ q = 0 := by
  refine ⟨?_,by rintro rfl; simp [even,sine,funext_iff]; norm_num⟩
  rintro ⟨a,b⟩
  have c (i) : cos (q i) > 0 := by
    unfold even at a
    have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases with rfl|rfl|rfl <;> linarith [cos_le_one (q 0),cos_le_one (q 1),cos_le_one (q 2)]
  ext i
  have d := abs_le.mp (dom i)
  have s : sin (q i) = 0 := congrFun b i
  apply (cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos,d.1] : -(2*π) < q i)
    (by linarith [pi_pos,d.2] : q i < 2*π)).mp
  have t := sin_sq_add_cos_sq (q i)
  rw [s] at t
  nlinarith only [t,c i,sq_nonneg (cos (q i) - 1),cos_le_one (q i)]

theorem south_sign : radial 0 = -1 := by
  norm_num [radial,jac,mag,even,sine,cosine]

#print axioms jac_det
#print axioms south
#print axioms south_sign

end YMCS.Terminal.Band
