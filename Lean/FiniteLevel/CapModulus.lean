import DualLoss
/-!
# A two-sided volume-uniform comparison with the finite free determinant on the admissible cap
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

def multiplier := dualTariff / tariff total

lemma tariff_pos : 0 < tariff total := by
  have h := total_pos
  unfold tariff
  positivity

lemma multiplier_ge : 1 ≤ multiplier := by
  rw [multiplier,le_div_iff₀ tariff_pos,dualTariff]
  linarith [deviation_nn]

lemma inverse_price (U : Field N) (m : ℝ) :
    dualTariff / 8 * ∑ j, sample U m j ≤
      multiplier * (curvatureCost * energy U + winding N m) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (expenses U m) (zero_le_one.trans multiplier_ge))
  unfold multiplier
  exact le_of_eq (by field_simp [tariff_pos.ne'])

theorem inverse_rough (a : Cap (1/30) U) {m : ℝ} (h : ∀ i, m ≤ ((N i).val:ℝ)) :
    ‖(dirac (1:Field N)).det‖ ≤ ‖(dirac U).det‖ *
      exp (multiplier * (curvatureCost * energy U + winding N m)) :=
  (inverse_absolute a (frame_center U) (supplied U h)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (inverse_price U m)) (norm_nonneg _))

theorem modulus (a : Cap (1/30) U) {m : ℝ} (h : ∀ i, m ≤ ((N i).val:ℝ)) :
    |Real.log ‖(dirac U).det‖ - Real.log ‖(dirac (1:Field N)).det‖| ≤
      multiplier * (curvatureCost * energy U + winding N m) := by
  have p := norm_pos_iff.mpr (cap_unit a).ne_zero
  have q := norm_pos_iff.mpr (det_ne N)
  have v := Real.log_le_log p (rough U h)
  have w := Real.log_le_log q (inverse_rough a h)
  rw [Real.log_mul q.ne' (exp_pos _).ne',Real.log_exp] at v
  rw [Real.log_mul p.ne' (exp_pos _).ne',Real.log_exp] at w
  have t := le_mul_of_one_le_left (add_nonneg (mul_nonneg curvature_pos.le
    (energy_nonneg U)) (winding_nn N m)) multiplier_ge
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end LocalDet

#print axioms LocalDet.tariff_pos
#print axioms LocalDet.multiplier_ge
#print axioms LocalDet.inverse_price
#print axioms LocalDet.inverse_rough
#print axioms LocalDet.modulus

end FiveBox
end YMCS.Marked.FiniteLevel
