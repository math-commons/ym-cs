import PlanarLines
/-!
# Uniform estimates for the direct term, images and zero mode
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real MeasureTheory
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Planar
variable {D N n i j : ℕ}

variable {s : ℝ}
lemma disc_low (h : 0 ≤ s) : 2*√s ≤ discriminant s := by
  apply le_of_sq_le_sq _ (show 0 ≤ discriminant s from sqrt_nonneg _)
  rw [mul_pow,Real.sq_sqrt h,discriminant,Real.sq_sqrt (by positivity)]
  nlinarith

lemma root_upper (h : 0 ≤ s) (v : s ≤ 8) : small s ≤ exp (-(√s)/4) := by
  have a : √s ≤ 3 := by rw [sqrt_le_iff]; constructor <;> linarith
  have e : s + √s/2 ≤ discriminant s := by
    apply le_of_sq_le_sq _ (show 0 ≤ discriminant s from sqrt_nonneg _)
    rw [discriminant,Real.sq_sqrt (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left a h,Real.sq_sqrt h]
  unfold small
  linarith [Real.add_one_le_exp (-(√s)/4)]

lemma root_power (h : 0 < s) (v : s ≤ 8) (n : ℕ) :
    small s ^ n ≤ exp (-(n * √s)/4) := by
  rw [show -(n * √s)/4 = n * (-(√s)/4) by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (small_pos h).le (root_upper h.le v) n

lemma root_denom (h : 0 < s) (v : s ≤ 8) (l : 4 ≤ N * √s) : 1/2 ≤ 1-small s^N := by
  have p := (root_power h v N).trans (Real.exp_le_exp.mpr (by linarith : -(N * √s)/4 ≤ -1))
  rw [Real.exp_neg] at p
  have e : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  have u : (exp 1)⁻¹ ≤ 1/2 := by rw [inv_eq_one_div]; gcongr
  linarith

lemma gradient_upper (h : 0 < s) (v : s ≤ 8) (a : 2 ≤ n) (b : 4*n ≤ N) :
    Odd.gradient s N n ≤ 3 := by
  have p := small_pos h
  have q := small_lt h
  have d : 0 < 1-small s ^ N := sub_pos.mpr (pow_lt_one₀ p.le q (by omega))
  have u : (small s^n - small s^(N-n))/(1-small s^N) ≤ 1 := by
    rw [div_le_iff₀ d]
    linarith [pow_le_one₀ p.le q.le (n:=n),
      pow_le_pow_of_le_one p.le q.le (show N-n ≤ N by omega)]
  rw [Odd.gradient_formula h a (by omega)]
  linarith [mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 1+s/4)]

lemma zero_gradient (a : 2 ≤ n) (b : 4*n ≤ N) : Odd.gradient 0 N n ≤ 3 := by
  apply le_of_tendsto ((Odd.regular_zero N n).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ)<8))] with s h v
  exact gradient_upper h (le_of_lt v) a b

#print axioms root_denom
#print axioms zero_gradient

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Planar
end
