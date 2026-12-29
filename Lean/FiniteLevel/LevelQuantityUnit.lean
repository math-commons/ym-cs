import LevelChartsEnd
/-!
# Two terms of the deletion series control both directions of the ratio
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Quantity
open Weak
open YMCS.Contour YMCS.Assignment YMCS.Monomials
variable {ι α E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    {r : ℝ}
variable (T : Terms ι α E r)
open scoped Ring
variable [Fintype ι] [Fintype α] [NormedSpace ℝ E] [BorelSpace E]
    [FiniteDimensional ℝ E] {P Q : ℂ} {B C : ℝ}
theorem unit (s : Summable (fun n : ℕ => ‖P^(n+1)‖ / (n+1 : ℝ)))
    (v : ∑' n : ℕ, ‖P^(n+1)‖ / (n+1 : ℝ) ≤ 1) : ‖P‖ ≤ 3/4 := by
  have k := (s.sum_le_tsum ({0,1} : Finset ℕ) (fun i _ => by positivity)).trans v
  norm_num [norm_pow] at k
  nlinarith

theorem ratio (n : Q ≠ 0) (e : ‖P * Q⁻¹ʳ - 1‖ ≤ 3/4) :
    Real.exp (-2) * ‖Q‖ ≤ ‖P‖ ∧ ‖P‖ ≤ Real.exp 2 * ‖Q‖ := by
  rw [Ring.inverse_eq_inv,← div_eq_mul_inv] at e
  have a := norm_sub_norm_le (P/Q) 1
  have b := norm_sub_norm_le (1:ℂ) (P/Q)
  rw [norm_sub_rev] at b
  rw [norm_one,norm_div] at a b
  have p := Real.add_one_le_exp (1:ℝ)
  have w : 4 ≤ Real.exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith
  have d := norm_pos_iff.mpr n
  rw [← le_div_iff₀ d,← div_le_iff₀ d,Real.exp_neg]
  exact ⟨(inv_anti₀ (by norm_num : 0 < (4:ℝ)) w).trans (by linarith),by linarith⟩

#print axioms unit
#print axioms ratio

end Quantity

end YMCS.Level.PureGuard
