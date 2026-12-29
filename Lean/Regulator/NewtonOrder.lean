import NewtonNoise
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j r : ℕ} {x : ℝ} {f g : ℕ → ℝ} {A B : ℝ}
variable {L R F C ε δ c w y : ℝ}

def degreeAt (R F : ℝ) (r : ℕ) := ⌊R*F/(16*r)⌋₊

lemma order_fits (a : 0 < R) (j : 0 < r) :
    ∀ᶠ F : ℝ in atTop, 0 < F ∧ R*F/32 ≤ (degreeAt R F r:ℝ)*r ∧
      (degreeAt R F r:ℝ)*r ≤ R*F/16 := by
  filter_upwards [eventually_gt_atTop (32*r/R)] with F x
  have z : 0 < F := lt_trans (by positivity) x
  have c : (0:ℝ) < r := by exact_mod_cast j
  have h := Nat.floor_le (show 0 ≤ R*F/(16*r) by positivity)
  have v := Nat.lt_floor_add_one (R*F/(16*r))
  have q := (div_lt_iff₀ a).mp x
  unfold degreeAt
  refine ⟨z,?_,?_⟩
  · linarith only [(div_lt_iff₀ (by positivity : (0:ℝ)<16*r)).mp v,q]
  linarith only [(le_div_iff₀ (by positivity : (0:ℝ)<16*r)).mp h]

lemma step_stride (a : 0 < R) (e : 0 < c) :
    ∃ r : ℕ, 0 < r ∧ ∀ᶠ F : ℝ in atTop,
      exp (-(c*F)) * 32^degreeAt R F r ≤ (1/2)^degreeAt R F r := by
  obtain ⟨r,h⟩ := exists_nat_gt (max 0 (R*log 64/c))
  obtain ⟨v,z⟩ := max_lt_iff.mp h
  have u := Nat.cast_pos.mp v
  refine ⟨r,u,?_⟩
  filter_upwards [order_fits a u] with F b
  rw [one_div,inv_pow,← one_div,le_div_iff₀ (by positivity),mul_assoc,← mul_pow,
    show (32:ℝ)*2=64 by norm_num,exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
  rw [← exp_log (show (0:ℝ)<64 by norm_num),← exp_nat_mul,exp_le_exp]
  have j := mul_le_mul_of_nonneg_right ((div_lt_iff₀ e).mp z).le b.1.le
  have l := mul_le_mul_of_nonneg_right b.2.2 (log_nonneg (by norm_num : (1:ℝ) ≤ 64))
  apply le_of_mul_le_mul_left _ v
  linarith only [j,l,mul_nonneg (mul_nonneg a.le b.1.le) (log_nonneg (by norm_num : (1:ℝ) ≤ 64))]

end
end YMCS.Torus.ShortTrace
