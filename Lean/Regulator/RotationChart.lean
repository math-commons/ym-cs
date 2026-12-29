import ProjectiveLink

open Matrix Filter
open scoped Topology
namespace YMCS.Ward.Link
open Torus Torus.Prediction Torus.Vacuum
noncomputable section

variable (a b c : Vec) (s : ℝ)
def quadratic := algebra a * algebra b + (algebra a + algebra b) * algebra c +
  (s:ℂ) • (algebra a * algebra b * algebra c)

lemma linear (u v : Vec) : algebra (u+v) = algebra u + algebra v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [algebra] <;> ring

theorem triple :
    Vacuum.line a s * Vacuum.line b s * Vacuum.line c s =
    Vacuum.line (a+b+c) s + ((s^2:ℝ):ℂ) • quadratic a b c s := by
  simp only [Vacuum.line,linear,quadratic,Complex.ofReal_mul,
    pow_two,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,smul_add,smul_smul,
    mul_assoc]
  abel

lemma cts : Continuous (quadratic a b c) :=
  continuous_const.add (Complex.continuous_ofReal.smul continuous_const)

theorem rotated (i : Axis) :
    coord (curve a s * curve b s * (curve c s)⁻¹).val i =
    coord (Vacuum.line (a+b+ -c) s + ((s^2:ℝ):ℂ) • quadratic a b (-c) s) i := by
  change coord ((curve a s).val * (curve b s).val * ((curve c s)⁻¹).val) i = _
  rw [normalized,normalized,reversed]
  simp only [Matrix.smul_mul,Matrix.mul_smul]
  repeat rw [same _ _ (nz _ _)]
  rw [triple]

def denom (m : Block) (t : ℝ) := 1 + t^2*(m 0 0).re

def rest (v : Vec) (m : Block) (t : ℝ) (i : Axis) :=
  ((color m i).re - v i * t * (m 0 0).re) / denom m t

theorem ratio (v : Vec) (m : Block) (t : ℝ) (i : Axis) (h : denom m t ≠ 0) :
    coord (Vacuum.line v t + ((t^2:ℝ):ℂ) • m) i =
      t*(v i + t*rest v m t i) := by
  have hc : color (Vacuum.line v t) i = (t:ℂ)*v i := by
    rw [Vacuum.line,color_add,scale,color_algebra,show color 1 i = 0 by simp [color,one_apply],zero_add]
  rw [coord,Matrix.add_apply,Complex.add_re,header,Matrix.smul_apply,smul_eq_mul,color_add,
    hc,scale]
  simp only [Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [rest,denom]
  unfold denom at h
  field_simp
  ring

end
end YMCS.Ward.Link
