import ChartVariation
import RealOrbits

open Matrix Filter
open scoped Topology
namespace YMCS.Ward.Link
open Torus Torus.Prediction Torus.Vacuum
noncomputable section

abbrev Vec := Axis → ℝ

def coord (m : Block) (i : Axis) := (m 0 0).re⁻¹ * (color m i).re

lemma scale (m : Block) (s : ℝ) (i : Axis) :
    color ((s:ℂ) • m) i = s * color m i := by
  fin_cases i <;> simp [color]

lemma same (m : Block) (s : ℝ) (h : s ≠ 0) (i : Axis) :
    coord ((s:ℂ) • m) i = coord m i := by
  simp only [coord,scale,Matrix.smul_apply,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ h]

lemma size (a : Vec) (s : ℝ) : 1 ≤ Prediction.size (Vacuum.line a s) := by
  rw [Prediction.size,quaternion_det (quaternion_line a s),Complex.ofReal_re]
  apply Real.one_le_sqrt.mpr
  simp [Vacuum.line,algebra,Complex.normSq_apply,one_apply]
  nlinarith [sq_nonneg (s * a 0),sq_nonneg (s * a 1),sq_nonneg (s * a 2)]

def weight (a : Vec) (s : ℝ) := (Prediction.size (Vacuum.line a s))⁻¹

theorem nz (a : Vec) (s : ℝ) : weight a s ≠ 0 :=
  inv_ne_zero (lt_of_lt_of_le zero_lt_one (size a s)).ne'

theorem normalized (a : Vec) (s : ℝ) :
    (curve a s).val = (weight a s : ℂ) • Vacuum.line a s := by
  have h : 1/2 ≤ Prediction.size (Vacuum.line a s) := le_trans (by norm_num) (size a s)
  simp only [curve,Prediction.choose,if_pos h,weight,Complex.ofReal_inv]

theorem reversed (a : Vec) (s : ℝ) :
    ((curve a s)⁻¹).val = (weight a s : ℂ) • Vacuum.line (-a) s := by
  rw [inv_adjugate,normalized,adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Vacuum.line,algebra,one_apply] <;> ring

lemma header (a : Vec) (s : ℝ) : ((Vacuum.line a s) 0 0).re = 1 := by
  simp [Vacuum.line,algebra,one_apply]

lemma extract (a : Vec) (s : ℝ) (i : Axis) :
    coord (curve a s).val i = s*a i := by
  rw [normalized,same _ _ (nz a s),coord,header]
  rw [Vacuum.line,color_add,scale,color_algebra,show color 1 i = 0 by simp [color,one_apply]]
  simp

end
end YMCS.Ward.Link
