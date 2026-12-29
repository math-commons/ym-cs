import DeckSeam
import DeckAction
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

open YMCS.HighForm

variable (a : Double M N)
def Double.states : State N ≃ State N := Equiv.prodCongr a.turn (Equiv.refl _)

lemma Double.shift_turn (V : Field N) (i : Axis) (x y : Site N) (c d : Color) :
    Torus.shift (a.roll V) i x y c d = a.phase x *
      Torus.shift V i (a.turn x) (a.turn y) c d * a.phase y := by
  simp only [Torus.shift,← a.roll_step,a.turn.injective.eq_iff]
  split
  next e =>
    subst y
    change seam x i * (V (a.turn x,i)).val c d = _
    rw [← mul_assoc (a.phase x) (seam _ _),← a.phase_seam]
    have h : a.phase (Torus.step x i)*a.phase (Torus.step x i) = 1 := turn_square _ _
    linear_combination -seam x i * (V (a.turn x,i)).val c d * h
  simp

lemma Double.hop_turn (V : Field N) (i : Axis) (x y : State N) :
    Torus.hop (a.roll V) i x y = a.phase x.1 *
      Torus.hop V i (a.states x) (a.states y) * a.phase y.1 := by
  have s (x) : star (a.phase x) = a.phase x := turn_star _ _
  simp only [Torus.hop,a.shift_turn,star_mul,s]
  simp only [Double.states,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply]
  ring

def Double.seams : Matrix (State N) (State N) ℂ := Matrix.diagonal (fun x => a.phase x.1)

theorem Double.dirac_turn (V : Field N) :
    dirac (a.roll V) = a.seams * (dirac V).submatrix a.states a.states * a.seams := by
  ext x y
  rw [Double.seams,mul_diagonal,diagonal_mul,submatrix_apply,dirac,dirac,of_apply,of_apply]
  simp only [a.states.injective.eq_iff,mul_sub,sub_mul,mul_sum,sum_mul]
  simp_rw [a.hop_turn]
  split
  · subst y
    rw [mul_right_comm (a.phase x.1) 2,show a.phase x.1 * a.phase x.1 = 1 from turn_square _ _,one_mul]
  simp

theorem Double.roll_det (k : ℤ) (V : Field N) :
    determinant k (a.roll V) = determinant k V := by
  have s : a.seams * a.seams = 1 := by
    rw [Double.seams,diagonal_mul_diagonal]
    have z : (fun x : State N => a.phase x.1 * a.phase x.1) = fun _ => (1:ℂ) :=
      funext fun _ => turn_square _ _
    rw [z,diagonal_one]
  have h := congrArg Matrix.det s
  rw [det_mul,det_one] at h
  rw [determinant,determinant,a.dirac_turn,det_mul,det_mul,
    det_submatrix_equiv_self,mul_right_comm,h,one_mul]

theorem Double.roll_paired (β : ℝ) (k : ℤ) (V : Field N) :
    paired β k (a.roll V) = paired β k V := by
  rw [paired,paired,a.roll_det,gauge,gauge,a.roll_energy]

end Repeated

end
end YMCS.Torus.Vacuum.Forest
