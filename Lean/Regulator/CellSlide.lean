import CellCrossing
import Mathlib.Tactic.LinearCombination
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Rigid
open WilsonFree
variable {N M : Shape}

variable (v : Site N)
def addr : Site N ≃ Site N := Equiv.addRight v
def lift : State N ≃ State N := Equiv.prodCongr (addr v) (Equiv.refl _)
def slide (V : Field N) : Field N := fun a => V (addr v a.1,a.2)

lemma addr_step (x : Site N) (i : Axis) : addr v (step x i) = step (addr v x) i := by
  change x + Pi.single i 1 + v = x + v + Pi.single i 1
  abel
lemma shift_turn (V : Field N) (i : Axis) (x y : Site N) (c d : Color) :
    Torus.shift (slide v V) i x y c d = phase v x *
      Torus.shift V i ((addr v) x) ((addr v) y) c d * phase v y := by
  simp only [Torus.shift,← addr_step v,(addr v).injective.eq_iff]
  split
  next e =>
    subst y
    change seam x i * (V ((addr v) x,i)).val c d = _
    rw [← mul_assoc (phase v x) (seam _ _),show phase v x * seam (addr v x) i = _ from through v x i]
    have h : phase v (Torus.step x i)*phase v (Torus.step x i) = 1 := phase_sq _ _
    linear_combination -seam x i * (V ((addr v) x,i)).val c d * h
  simp

lemma hop_turn (V : Field N) (i : Axis) (x y : State N) :
    Torus.hop (slide v V) i x y = phase v x.1 *
      Torus.hop V i ((lift v) x) ((lift v) y) * phase v y.1 := by
  have s (x) : star (phase v x) = phase v x := phase_real _ _
  simp only [Torus.hop,shift_turn v,star_mul,s]
  simp only [lift,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply]
  ring

def twists : Matrix (State N) (State N) ℂ := Matrix.diagonal (fun x => phase v x.1)

theorem dirac_turn (V : Field N) :
    dirac (slide v V) = (twists v) * (dirac V).submatrix (lift v) (lift v) * (twists v) := by
  ext x y
  rw [twists,mul_diagonal,diagonal_mul,submatrix_apply,dirac,dirac,of_apply,of_apply]
  simp only [(lift v).injective.eq_iff,mul_sub,sub_mul,mul_sum,sum_mul]
  simp_rw [hop_turn v]
  split
  · subst y
    rw [mul_right_comm (phase v x.1) 2,show phase v x.1 * phase v x.1 = 1 from phase_sq _ _,one_mul]
  simp

theorem slide_det (k : ℤ) (V : Field N) :
    determinant k (slide v V) = determinant k V := by
  have s : (twists v) * (twists v) = 1 := by
    rw [twists,diagonal_mul_diagonal]
    have z : (fun x : State N => phase v x.1 * phase v x.1) = fun _ => (1:ℂ) :=
      funext fun _ => phase_sq _ _
    rw [z,diagonal_one]
  have h := congrArg Matrix.det s
  rw [det_mul,det_one] at h
  rw [determinant,determinant,dirac_turn v,det_mul,det_mul,
    det_submatrix_equiv_self,mul_right_comm,h,one_mul]


end Rigid

end
end YMCS.Torus
