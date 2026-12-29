import ColourRows
/-!
# From local envelopes to a global determinant ratio
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace LocalDet
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
open WilsonFree
variable {N : Shape}

open Vacuum (defect)
open Ward.Path RootCount

lemma charge_bound {U : Field N} {j : State N} {D : ℝ} (h : Envelope U j D) :
    (∑ p, amount (rotated U p) j) ≤ tariff total * D := by
  unfold amount loss
  rw [← sum_div,div_le_iff₀ (zero_lt_one.trans_le (at_least j))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (tariff_sum j) h.pos) (zero_le_one.trans (at_least j)))
  rw [sum_mul,sum_mul]
  simp only [weight,← sum_sub_distrib,split_entry]
  rw [sum_comm]
  exact sum_le_sum fun i _ => (row_control h i).row h.pos (row_nonneg j i) (at_least j)
    _ (norm_entry i j)

theorem power_bound {U : Field N} {g : Site N → Frames N} (center : ∀ x, g x x = 1)
    {D : State N → ℝ} (h : ∀ j : State N, Envelope (rotate (g j.1) U) j (D j)) :
    (ratio U)^4 ≤ exp (tariff total * ∑ j, D j) := by
  have e := prod_le_prod (s:=univ) (fun (_ : Fin 4) _ => ratio_pos U)
    (fun p _ => conjugate_compare U center (palette p))
  rw [prod_const,card_univ,Fintype.card_fin,← Real.exp_sum,sum_comm] at e
  rw [mul_sum]
  exact e.trans (Real.exp_le_exp.mpr (sum_le_sum fun j _ => charge_bound (h j)))

theorem absolute_bound {U : Field N} {g : Site N → Frames N} (center : ∀ x, g x x = 1)
    {D : State N → ℝ} (h : ∀ j : State N, Envelope (rotate (g j.1) U) j (D j)) :
    ‖(dirac U).det‖ ≤ ‖(dirac (1:Field N)).det‖ * exp ((tariff total / 8) * ∑ j, D j) := by
  have p := power_bound center h
  rw [mul_comm,← div_le_iff₀ (norm_pos_iff.mpr (det_ne N))]
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (exp_pos _).le
  rw [← Real.exp_nat_mul,show (↑(8:ℕ):ℝ) * (tariff total / 8 * ∑ j, D j) =
    tariff total * ∑ j, D j by norm_num; ring,show (8:ℕ) = 2*4 from rfl,pow_mul,div_pow]
  exact p

end LocalDet

#print axioms LocalDet.charge_bound
#print axioms LocalDet.power_bound
#print axioms LocalDet.absolute_bound

end FiveBox
end YMCS.Marked.FiniteLevel
