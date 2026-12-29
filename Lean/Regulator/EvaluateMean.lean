import CoefficientMean
import Evaluation
import CompactMean

open Finset Filter
namespace YMCS.MeanSeries
open YMCS.AbsoluteSeries YMCS.Evaluation YMCS.Torus YMCS.Torus.Vacuum
open scoped Classical
noncomputable section
variable {J : Type*} [AddCommMonoid J] {M : Shape} {l : ℕ+}

def read (v : Value J) (B : Two (A J)) : Block := B.map (evaluate v)

lemma read_one (v : Value J) : read v 1 = 1 := by
  ext i j
  simp [read,Matrix.one_apply]

lemma read_mul (v : Value J) (B C : Two (A J)) :
    read v (B*C) = read v B * read v C := by
  ext i j
  simp [read,Matrix.mul_apply]

lemma read_det (v : Value J) (B : Two (A J)) :
    evaluate v B.det = (read v B).det := by
  simp [read,Matrix.det_fin_two]

lemma positive_solution (x : ℝ) (z : ℂ) (hx : 0 < x) (hz : ‖z‖ ≤ 1/8)
    (e : (x:ℂ) * (1+z)^2 = 1) :
    1+z = ((Real.sqrt x:ℂ)⁻¹) := by
  have h0 : 0 < (1+z).re := by
    rw [Complex.add_re,Complex.one_re]
    linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1]
  have hn := Real.sqrt_pos.2 hx
  have he : (1+z)^2 = ((Real.sqrt x:ℂ)⁻¹)^2 := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hx.ne')
    rw [e,inv_pow,← Complex.ofReal_pow,Real.sq_sqrt hx.le,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx.ne')]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact h
  · rw [h,Complex.neg_re,← Complex.ofReal_inv,Complex.ofReal_re] at h0
    linarith [inv_pos.mpr hn]

theorem read_normalized {B : Two (A J)} {z : A J} (v : Value J)
    (h : Near B (1/32)) (b : Branch B z)
    (q : QuaternionForm (read v B)) (fallback : Block) :
    read v ((1+z) • B) = Prediction.choose (read v B) fallback := by
  have hd : ‖B.det-1‖ ≤ 1/8 := h.det.trans (by norm_num)
  have hz : ‖evaluate v z‖ ≤ 1/8 := (contract v z).trans (b.small.trans hd)
  have he := congrArg (evaluate v) b.eqn
  rw [map_mul,map_pow,map_add,map_one,read_det] at he
  have det : (((read v B).det.re:ℝ):ℂ) = (read v B).det := by
    rw [quaternion_det q,Complex.ofReal_re]
  have e : ‖evaluate v (B.det-1)‖ ≤ 1/8 := (contract _ _).trans hd
  rw [map_sub,map_one,read_det] at e
  have d := (Complex.abs_re_le_norm _).trans e
  rw [Complex.sub_re,Complex.one_re] at d
  have x : 7/8 ≤ (read v B).det.re := by linarith [(abs_le.mp d).1]
  have pos : 0 < (read v B).det.re := by linarith
  have p : 1/2 ≤ Prediction.size (read v B) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have t := positive_solution _ _ pos hz (by rw [det]; exact he)
  rw [Prediction.choose,if_pos p]
  ext i j
  simp only [read,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul,map_add,map_one,t]
  rfl

end
end YMCS.MeanSeries
