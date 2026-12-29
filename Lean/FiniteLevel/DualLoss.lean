import DualOrthogonal
/-!
# Summed inverse-adjoint losses under the same local energy envelope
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

open WilsonFree.Layers
open Vacuum (defect)
variable {U : Field N} {ε : ℝ}

lemma opposite_charge {j : State N} {D : ℝ} (h : Envelope U j D) :
    (∑ p, -amount (rotated U p) j) ≤ tariff total * D := by
  simp only [amount,loss,← neg_div,neg_sub]
  rw [← sum_div,div_le_iff₀ (zero_lt_one.trans_le (at_least j))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (tariff_sum j) h.pos) (zero_le_one.trans (at_least j)))
  rw [sum_mul,sum_mul]
  simp only [weight,← sum_sub_distrib,split_entry]
  rw [sum_comm]
  exact sum_le_sum fun i _ => negative_row (row_control h i) h.pos (row_nonneg j i)
    (at_least j) _ (norm_entry i j)

lemma deviation_nn : 0 ≤ deviation := by unfold deviation; positivity

lemma single_charge (a : Cap (1/30) U) {j : State N} {D : ℝ} (h : Envelope U j D)
    (p : Fin 4) :
    loss (output (rotated U p)) j ≤ deviation * D + -amount (rotated U p) j := by
  rw [← sub_eq_add_neg,le_sub_iff_add_le,amount,loss,loss,← add_div,
    pair_balance (U:=rotated U p) (a.rotate (fun _ => palette p)),div_le_iff₀ (zero_lt_one.trans_le (at_least j))]
  exact (pair_deviation a h p).trans
    (le_mul_of_one_le_right (mul_nonneg deviation_nn h.pos) (at_least j))

def dualTariff := 4 * deviation + tariff total

lemma dual_charge (a : Cap (1/30) U) {j : State N} {D : ℝ} (h : Envelope U j D) :
    ∑ p, loss (output (rotated U p)) j ≤ dualTariff * D := by
  refine (sum_le_sum (s:=univ) fun p _ => single_charge a h p).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,dualTariff,
    add_mul,mul_assoc]
  norm_num
  simpa using opposite_charge h

theorem inverse_absolute (a : Cap (1/30) U) {g : Site N → Frames N}
    (center : ∀ x, g x x = 1) {D : State N → ℝ}
    (h : ∀ j : State N, Envelope (rotate (g j.1) U) j (D j)) :
    ‖(dirac (1:Field N)).det‖ ≤ ‖(dirac U).det‖ * exp ((dualTariff / 8) * ∑ j, D j) := by
  have p : (reverseRatio U)^4 ≤ exp (dualTariff * ∑ j, D j) := by
    rw [mul_sum]
    exact (inverse_compare a center).trans (Real.exp_le_exp.mpr
      (sum_le_sum fun j _ => dual_charge (a.rotate (g j.1)) (h j)))
  rw [mul_comm,← div_le_iff₀ (norm_pos_iff.mpr (cap_unit a).ne_zero)]
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (exp_pos _).le
  rw [← Real.exp_nat_mul,show (↑(8:ℕ):ℝ) * (dualTariff / 8 * ∑ j, D j) =
    dualTariff * ∑ j, D j by norm_num; ring,show (8:ℕ) = 2*4 from rfl,pow_mul,div_pow]
  exact p

end LocalDet

#print axioms LocalDet.opposite_charge
#print axioms LocalDet.deviation_nn
#print axioms LocalDet.single_charge
#print axioms LocalDet.dual_charge
#print axioms LocalDet.inverse_absolute

end FiveBox
end YMCS.Marked.FiniteLevel
