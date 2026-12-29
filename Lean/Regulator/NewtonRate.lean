import NewtonOrder
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j r : ℕ} {x : ℝ} {f g : ℕ → ℝ} {A B : ℝ}
variable {L R F C ε δ c w y : ℝ}

lemma gain (a : 0 < R) (u : 0 < r) (x : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ F : ℝ in atTop,
      exp x * ((1/2)^degreeAt R F r + (1/2)^degreeAt R F r) ≤ exp (-(b*F)) := by
  have d : 0 < log 2 := Real.log_pos (by norm_num)
  let b := R*log 2/(64*r)
  have q : 0 < b := by unfold b; positivity
  refine ⟨b,q,?_⟩
  filter_upwards [order_fits a u,eventually_ge_atTop ((x+log 2)/b)] with F h f
  have p : 2*b*F ≤ degreeAt R F r * log 2 := by
    unfold b
    have j := h.2.1
    have i : (0:ℝ) < r := Nat.cast_pos.mpr u
    field_simp
    linarith only [j]
  rw [← two_mul,one_div,inv_pow,← exp_log (by norm_num : (0:ℝ)<2),← exp_nat_mul,
    ← exp_neg,← exp_add,← exp_add,exp_le_exp]
  linarith only [p,(div_le_iff₀ q).mp f]

lemma step_precision (a : 0 < R) (e : 0 < c) (x : ℝ) :
    ∃ (r : ℕ) (b : ℝ), 0 < r ∧ 0 < b ∧ b ≤ c ∧ ∀ᶠ F : ℝ in atTop,
      exp x * ((1/2)^degreeAt R F r + exp (-(c*F))*32^degreeAt R F r) ≤ exp (-(b*F)) := by
  obtain ⟨r,p,y⟩ := step_stride a e
  obtain ⟨b,d,t⟩ := gain a p x
  refine ⟨r,min b c,p,lt_min d e,min_le_right _ _,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),y,t] with F f m g
  refine le_trans ?_ (g.trans (exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right (min_le_left b c) f.le))))
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl m) (exp_pos _).le

end
end YMCS.Torus.ShortTrace
