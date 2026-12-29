import LevelTariffRows
/-!
# Small deletion ratios give a proportional price
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Tariff
open Quantity
open Weak
open YMCS.Contour YMCS.Assignment YMCS.Monomials
variable {ι α E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    {r : ℝ}
variable (T : Terms ι α E r)
open scoped Ring
variable [Fintype ι] [Fintype α] [NormedSpace ℝ E] [BorelSpace E]
    [FiniteDimensional ℝ E] {P Q : ℂ} {B C : ℝ}

variable {x : ℝ}
theorem first (s : Summable (fun n : ℕ => ‖P^(n+1)‖ / (n+1 : ℝ)))
    (v : ∑' n : ℕ, ‖P^(n+1)‖ / (n+1 : ℝ) ≤ x) : ‖P‖ ≤ x := by
  simpa using (s.sum_le_tsum {0} (fun i _ => by positivity)).trans v

theorem nearby (p : 0 < x) (q : x ≤ 1/2) (n : Q ≠ 0)
    (e : ‖P * Q⁻¹ʳ - 1‖ ≤ x) (a : Quantity.Within C Q) :
    Quantity.Within (2*x+C) P := by
  rw [Ring.inverse_eq_inv,← div_eq_mul_inv] at e
  have d := norm_pos_iff.mpr n
  have w := norm_sub_norm_le (P/Q) 1
  have v := norm_sub_norm_le (1:ℂ) (P/Q)
  rw [norm_sub_rev] at v
  rw [norm_one,norm_div] at w v
  have u := Real.add_one_le_exp (2*x)
  have l : Real.exp (-(2*x)) ≤ 1-x := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    nlinarith
  rw [Quantity.Within,neg_add,Real.exp_add,Real.exp_add]
  exact ⟨(mul_le_mul_of_nonneg_left a.1 (Real.exp_pos _).le).trans
    ((le_div_iff₀ d).mp (by linarith)),
    ((div_le_iff₀ d).mp (by linarith : ‖P‖/‖Q‖ ≤ Real.exp (2*x))).trans
    (mul_le_mul_of_nonneg_left a.2 (Real.exp_pos _).le)⟩

#print axioms first
#print axioms nearby

end Tariff

end YMCS.Level.PureGuard
