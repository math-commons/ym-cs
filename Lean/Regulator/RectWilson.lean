import RectMotionLaw
import DeckWilson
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

variable {a : Rect M N} (g : Translation a)
def Translation.states : State N ≃ State N := Equiv.prodCongr g.turn (Equiv.refl _)

lemma Translation.shift_turn (V : Field N) (i : Axis) (x y : Site N) (c d : Color) :
    Torus.shift (g.roll V) i x y c d = g.phase x *
      Torus.shift V i (g.turn x) (g.turn y) c d * g.phase y := by
  simp only [Torus.shift,← g.roll_step,g.turn.injective.eq_iff]
  split
  next e =>
    subst y
    change seam x i * (V (g.turn x,i)).val c d = _
    rw [← mul_assoc (g.phase x) (seam _ _),← g.phase_seam]
    have h : g.phase (Torus.step x i)*g.phase (Torus.step x i) = 1 := turn_square _ _
    linear_combination -seam x i * (V (g.turn x,i)).val c d * h
  simp

lemma Translation.hop_turn (V : Field N) (i : Axis) (x y : State N) :
    Torus.hop (g.roll V) i x y = g.phase x.1 *
      Torus.hop V i (g.states x) (g.states y) * g.phase y.1 := by
  have s (x) : star (g.phase x) = g.phase x := turn_star _ _
  simp only [Torus.hop,g.shift_turn,star_mul,s]
  simp only [Translation.states,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply]
  ring

def Translation.seams : Matrix (State N) (State N) ℂ := Matrix.diagonal (fun x => g.phase x.1)

theorem Translation.dirac_turn (V : Field N) :
    dirac (g.roll V) = g.seams * (dirac V).submatrix g.states g.states * g.seams := by
  ext x y
  rw [Translation.seams,mul_diagonal,diagonal_mul,submatrix_apply,dirac,dirac,of_apply,of_apply]
  simp only [g.states.injective.eq_iff,mul_sub,sub_mul,mul_sum,sum_mul]
  simp_rw [g.hop_turn]
  split
  · subst y
    rw [mul_right_comm (g.phase x.1) 2,show g.phase x.1 * g.phase x.1 = 1 from turn_square _ _,one_mul]
  simp

theorem Translation.roll_det (k : ℤ) (V : Field N) :
    determinant k (g.roll V) = determinant k V := by
  have s : g.seams * g.seams = 1 := by
    rw [Translation.seams,diagonal_mul_diagonal]
    have z : (fun x : State N => g.phase x.1 * g.phase x.1) = fun _ => (1:ℂ) :=
      funext fun _ => turn_square _ _
    rw [z,diagonal_one]
  have h := congrArg Matrix.det s
  rw [det_mul,det_one] at h
  rw [determinant,determinant,g.dirac_turn,det_mul,det_mul,
    det_submatrix_equiv_self,mul_right_comm,h,one_mul]

theorem Translation.roll_paired (β : ℝ) (k : ℤ) (V : Field N) :
    paired β k (g.roll V) = paired β k V := by
  rw [paired,paired,g.roll_det,gauge,gauge,g.roll_energy]

end Repeated

end
end YMCS.Torus.Vacuum.Forest
