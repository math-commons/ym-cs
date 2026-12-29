import NormalTerminal
/-!
# An explicit global tail bound for Taylor polynomials in growing dimension
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Normal

open MeasureTheory
variable {ι : Type*} [Fintype ι] {b : ι → ℂ}


open Real
variable {L R : ℝ} {m : ℕ}

def radiusSq (x : ι → ℝ) := ∑ i, (x i)^2

lemma sq_bound (x : ι → ℝ) : ‖x‖^2 ≤ radiusSq x := by
  have n : 0 ≤ radiusSq x := sum_nonneg fun _ _ => sq_nonneg _
  have h : ‖x‖ ≤ √(radiusSq x) := by
    refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr fun i => ?_
    conv_lhs => rw [Real.norm_eq_abs,← sqrt_sq_eq_abs]
    apply sqrt_le_sqrt
    exact single_le_sum (f := fun i => (x i)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  exact (sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mpr h |>.trans_eq (sq_sqrt n)

lemma conversion (x : ι → ℝ) :
    bell (1/2) x = exp (radiusSq x / 2) * bell 1 x := by
  rw [bell,bell,← Real.exp_sum,← Real.exp_sum,← exp_add,
    ← mul_sum,← mul_sum,radiusSq]
  congr 1
  ring

lemma discount (x : ι → ℝ) : bell 1 x ≤ bell (1/2) x := by
  rw [conversion]
  exact le_mul_of_one_le_left (bell_pos _ _).le (one_le_exp_iff.mpr
    (div_nonneg ((sq_nonneg _).trans (sq_bound x)) (by norm_num)))

lemma tail {x : ι → ℝ} (h : 0 < L) (big : 4*(m:ℝ) ≤ L^2) (u : L ≤ ‖x‖) :
    (‖x‖/L)^m * bell 1 x ≤ (1/2)^m * bell (1/2) x := by
  let t := ‖x‖/L
  have ht : 1 ≤ t := (one_le_div h).mpr u
  have ha : 2*t ≤ Real.exp (2*t^2) := by
    nlinarith [Real.add_one_le_exp (2*t^2)]
  have hb : (m:ℝ)*(2*t^2) ≤ radiusSq x / 2 := by
    have a := mul_le_mul_of_nonneg_right big (sq_nonneg t)
    have e : L^2*t^2 = ‖x‖^2 := by unfold t; field_simp
    linarith only [a,e,sq_bound x]
  have e := (pow_le_pow_left₀ (by linarith only [ht] : 0 ≤ 2*t) ha m).trans
    ((exp_nat_mul (2*t^2) m).ge.trans (exp_le_exp.mpr hb))
  have a := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ ((1:ℝ)/2)^m)
  rw [← mul_pow, show (1:ℝ)/2*(2*t) = t by ring] at a
  rw [conversion, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right a (bell_pos _ _).le

lemma plain_bound (x : ι → ℝ) : ‖place 1 x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  simpa [place] using norm_le_pi_norm x i

#print axioms sq_bound
#print axioms conversion
#print axioms tail
#print axioms plain_bound

end YMCS.Normal
