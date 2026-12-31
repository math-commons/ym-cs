import JetScaleSum
/-!
# Iterating a response with exponentially small local errors

An arbitrary fixed norm price for the low lift is admissible. A sufficiently
large power of the physical separation absorbs it.
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Curvature.Scales
open Real

theorem absorb_lift {K c x y N M u v P : ℝ} {d : ℕ}
    (hc : 0 < c) (hp : 0 ≤ P) (hk : 2*K^2 ≤ (2:ℝ)^d)
    (hy : 0 ≤ y) (hx : 2*y ≤ x) (hm : 0 ≤ M) (lift : M ≤ K*N)
    (past : x^d * |u| ≤ 2*P*price c (d+6)*M^2)
    (step : |v-u| ≤ P*(x^6*exp (-(c*x)))*N^2) :
    y^d * |v| ≤ 2*P*price c (d+6)*N^2 := by
  have xx : 0 ≤ x := by linarith
  have pp : 0 ≤ price c (d+6) := by unfold price; positivity
  have h : 2*K^2*y^d ≤ x^d := by
    refine (mul_le_mul_of_nonneg_right hk (pow_nonneg hy _)).trans ?_
    rw [← mul_pow]
    gcongr
  have a : y^d * |u| ≤ P*price c (d+6)*N^2 := by
    by_cases k : K = 0
    · rw [k,zero_mul] at lift
      rw [show M = 0 by linarith,zero_pow (by decide : 2 ≠ 0),mul_zero] at past
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy (by linarith : y ≤ x) d)
        (abs_nonneg u)).trans (past.trans (by positivity))
    apply (mul_le_mul_iff_right₀ (show 0 < 2*K^2 by positivity)).mp
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans (past.trans ?_)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm lift 2)
      (by positivity : 0 ≤ 2*P*price c (d+6))).trans_eq ?_
    ring
  have b : y^d * |v-u| ≤ P*price c (d+6)*N^2 := by
    refine (mul_le_mul (pow_le_pow_left₀ hy (by linarith : y ≤ x) d) step
      (abs_nonneg _) (by positivity)).trans ?_
    have g := monomial hc xx (d+6)
    rw [pow_add] at g
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left g hp) (sq_nonneg N))
    ring
  have f : |v| ≤ |v-u| + |u| := by simpa using abs_add_le (v-u) u
  refine (mul_le_mul_of_nonneg_left f (pow_nonneg hy d)).trans ?_
  rw [mul_add]
  linarith

#print axioms absorb_lift
end YMCS.Curvature.Scales
end
