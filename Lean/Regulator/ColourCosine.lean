import DisplacedWindow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Calculus.MeanValue
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Angular
open Colour
noncomputable section

open NormedSpace
open scoped Matrix.Norms.Operator

lemma unit_square (x : Triple) (hx : ‖x‖ = 1) : lie x * lie x = -1 := by
  have e := mul_adjugate (lie x)
  have h : (lie x).adjugate = - lie x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lie,algebra,adjugate_fin_two]
  rw [h,mul_neg,Colour.measure,hx] at e
  simpa using congrArg Neg.neg e

lemma trig_unit {B : Block} (h : B * B = -1) (t : ℝ) :
    exp (t • B) = Real.cos t • (1:Block) + Real.sin t • B := by
  let f := fun t : ℝ => Real.cos t • (1:Block) + Real.sin t • B
  have d (z : ℝ) : HasDerivAt f (B * f z) z := by
    have r := ((Real.hasDerivAt_cos z).smul_const (1:Block)).add
      ((Real.hasDerivAt_sin z).smul_const B)
    rw [show B * f z = -Real.sin z • (1:Block) + Real.cos z • B by
      simp only [f,mul_add,Matrix.mul_smul,mul_one,h,smul_neg,neg_smul,add_comm]]
    exact r
  let g := fun z : ℝ => exp (z • -B) * f z
  have u (z : ℝ) : HasDerivAt g 0 z := by
    have r := (hasDerivAt_exp_smul_const (-B) z).mul (d z)
    rw [mul_neg,neg_mul,mul_assoc,neg_add_cancel] at r
    exact r
  have a := is_const_of_deriv_eq_zero (fun z => (u z).differentiableAt)
    (fun z => (u z).deriv) t 0
  have v : exp (t • B) * exp (t • -B) = (1:Block) := by
    rw [smul_neg,← Matrix.exp_add_of_commute _ _ (Commute.refl (t • B)).neg_right,
      add_neg_cancel,exp_zero]
  have j := congrArg (exp (t • B) * ·) a
  simp only [g,← mul_assoc,v,one_mul,zero_smul,exp_zero] at j
  simpa [f] using j.symm

/-- Coordinates for the actual matrix exponential in the regulator. -/
theorem cosine (x : Triple) :
    (move x).val = Real.cos ‖x‖ • (1:Block) + Real.sinc ‖x‖ • lie x := by
  by_cases h : x = 0
  · subst x
    have g : lie 0 = 0 := generator.map_zero
    simp [move_zero,g]
  have p := norm_pos_iff.mpr h
  let y := ‖x‖⁻¹ • x
  have n : ‖y‖ = 1 := by
    unfold y
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ p.ne']
  have e := trig_unit (unit_square y n) ‖x‖
  unfold y at e
  rw [times,smul_inv_smul₀ p.ne',smul_smul,← div_eq_mul_inv,← Real.sinc_of_ne_zero p.ne'] at e
  exact e

end
end YMCS.Torus.Vacuum.Angular
