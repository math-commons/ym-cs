import MaskCut
set_option autoImplicit false
open MeasureTheory Real Filter
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Comparison.Laws
noncomputable section
variable {M : Shape} {I J : Laws M} {t : ℝ}

def Reliable (I J : Laws M) (t : ℝ) :=
  J.trace ≠ 0 ∧ ‖J.trace / I.trace - 1‖ ≤ 2*exp (-(4*t)) ∧
    ∀ f : Field M → ℂ, Measurable f → (∀ x, ‖f x‖ ≤ 1) →
      ‖I.normalizedProbe f - J.normalizedProbe f‖ ≤ exp (-t)

theorem reliable (ht : 5 ≤ t) (n : 0 < ‖I.trace‖)
    (h : (I.sub J).mass / ‖I.trace‖ ≤ 2*exp (-(4*t)))
    (v : J.mass / ‖I.trace‖ ≤ exp (2*t)) : Reliable I J t := by
  have q := (div_le_div_of_nonneg_right (I.diff_trace J) n.le).trans h
  have e : 2*exp (-(4*t)) ≤ 1/2 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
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
  have y : 6 ≤ exp t := by linarith [add_one_le_exp t]
  rw [show 2 * exp (2*t) * (2*exp (-(4*t))) = 4*(exp (2*t)*exp (-(4*t))) by ring,← exp_add,show 2*t + -(4*t) = -(2*t) by ring]
  exact le_trans (by linarith only [c₀])
    ((mul_le_mul_of_nonneg_right y (exp_pos (-(2*t))).le).trans_eq
      (by rw [← exp_add]; congr 1; ring))

end
end YMCS.Torus.Vacuum.Comparison.Laws
