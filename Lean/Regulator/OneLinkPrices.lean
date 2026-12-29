import WilsonDyadic
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

open Colour
open scoped ENNReal


open Real
structure Prices (c D : ℝ) : Prop where
  price : 0 ≤ D
  lower : ∀ u : ℝ, 1 ≤ u → exp (-D - 3*log u) ≤ smallMass ((u⁻¹)^2)
  upper : ∀ u : ℝ, 1 ≤ u → normal ((c*u)^2) ≤ exp (D - 3*log u)

lemma three_log {u : ℝ} (h : 0 < u) : exp (3 * log u) = u^3 := by
  simpa [exp_log h] using exp_nat_mul (log u) 3

/-- Both one-link constants are independent of the shape and cutoff. -/
theorem prices {c : ℝ} (g : 0 < c) : ∃ D, Prices c D := by
  obtain ⟨a,p,b⟩ := small_lower
  obtain ⟨d,e,k⟩ := normal_upper
  let D := |log a| + |log (d/c^3)|
  have t : 0 ≤ D := by unfold D; positivity
  have r : exp (-D) ≤ a := by
    rw [← le_log_iff_exp_le p]
    unfold D
    linarith only [neg_le_abs (log a),abs_nonneg (log (d/c^3))]
  have f : d/c^3 ≤ exp D := by
    rw [← log_le_iff_le_exp (by positivity)]
    unfold D
    linarith only [le_abs_self (log (d/c^3)),abs_nonneg (log a)]
  refine ⟨D,t,?_,?_⟩
  · intro u h
    have j := zero_lt_one.trans_le h
    rw [exp_sub,three_log j]
    refine le_trans (div_le_div_of_nonneg_right r (by positivity)) ?_
    simpa only [inv_pow,div_eq_mul_inv] using b (u⁻¹) (by positivity) (inv_le_one_of_one_le₀ h)
  · intro u h
    have j := zero_lt_one.trans_le h
    rw [exp_sub,three_log j]
    refine (k _ (mul_pos g j)).trans ?_
    rw [mul_pow,← div_div]
    exact div_le_div_of_nonneg_right f (by positivity)

end
end YMCS.Torus.Vacuum.Forest
