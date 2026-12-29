import RectProbe
set_option autoImplicit false
open MeasureTheory Real Filter
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Comparison.Laws
noncomputable section
variable {M : Shape} {I J : Laws M} {t : ℝ}

lemma normalized_diff {a b x y : ℂ} {ε C : ℝ}
    (n : a ≠ 0) (m : ‖a‖/2 ≤ ‖b‖) (h : ‖a-b‖/‖a‖ ≤ ε)
    (u : ‖x-y‖/‖a‖ ≤ ε) (v : ‖y‖/‖a‖ ≤ C) :
    ‖x/a - y/b‖ ≤ ε + (2*C)*ε := by
  have w := norm_pos_iff.mpr n
  have p : 0 < ‖b‖ := (half_pos w).trans_le m
  have k := norm_pos_iff.mp p
  have s : ‖y‖/‖b‖ ≤ 2*C := by
    apply (div_le_div_of_nonneg_left (norm_nonneg _) (half_pos w) m).trans
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 2))
    field_simp
  rw [show x/a - y/b = (x-y)/a - y/b*((a-b)/a) by field_simp; ring]
  refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
  · rwa [norm_div]
  rw [norm_mul,norm_div,norm_div]
  exact mul_le_mul s h (by positivity) ((by positivity : 0 ≤ ‖y‖/‖b‖).trans s)

theorem accurate (ht : 2 ≤ t) (n : 0 < ‖I.trace‖)
    (h : (I.sub J).mass / ‖I.trace‖ ≤ exp (-(4*t)))
    (v : J.mass / ‖I.trace‖ ≤ exp (2*t)) : Accurate I J t := by
  have q := (div_le_div_of_nonneg_right (I.diff_trace J) n.le).trans h
  have e : exp (-(4*t)) ≤ 1/2 := by
    rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
    norm_num
    linarith [add_one_le_exp (4*t)]
  have m : ‖I.trace‖/2 ≤ ‖J.trace‖ := by
    linarith only [norm_sub_norm_le I.trace J.trace,(div_le_iff₀ n).mp (q.trans e)]
  have a := norm_pos_iff.mp n
  refine ⟨norm_pos_iff.mp ((half_pos n).trans_le m),?_,?_⟩
  · rw [div_sub_one a,norm_div,norm_sub_rev]
    exact q
  intro f c b
  refine (normalized_diff a m q ((div_le_div_of_nonneg_right (probe_diff I J c b) n.le).trans h)
    ((div_le_div_of_nonneg_right (probe_le J b) n.le).trans v)).trans ?_
  have c₀ : exp (-(4*t)) ≤ exp (-(2*t)) := exp_le_exp.mpr (by linarith)
  have y : 3 ≤ exp t := by linarith [add_one_le_exp t]
  rw [mul_assoc,← exp_add,show 2*t + -(4*t) = -(2*t) by ring]
  exact le_trans (by linarith only [c₀])
    ((mul_le_mul_of_nonneg_right y (exp_pos (-(2*t))).le).trans_eq
      (by rw [← exp_add]; congr 1; ring))

end
end YMCS.Torus.Vacuum.Comparison.Laws
