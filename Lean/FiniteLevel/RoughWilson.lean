import NearestEnvelope
/-!
# An exponential winding bound for the rough Wilson determinant on arbitrary rectangular tori
The reference is the finite free determinant on the same torus and with the same seams.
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

open Vacuum.Forest
open LatticePaths

def curvatureCost : ℝ := tariff total / 8 * (areaFactor * price 4 slow 0)
def windingCost : ℝ := tariff total / 8 * (4 * wrapFactor)

def winding (N : Shape) (m : ℝ) :=
  windingCost * (Fintype.card (Site N) : ℝ) * exp (-slow * m)

lemma curvature_pos : 0 < curvatureCost := by
  have p := total_pos
  have q := price_pos slow_pos
  have r := area_pos
  unfold curvatureCost tariff
  positivity

lemma winding_pos : 0 < windingCost := by
  have p := total_pos
  have r := wrap_pos
  unfold windingCost tariff
  positivity

lemma winding_nn (N : Shape) (m : ℝ) : 0 ≤ winding N m :=
  mul_nonneg (mul_nonneg winding_pos.le (Nat.cast_nonneg _)) (exp_pos _).le

lemma expenses (U : Field N) (m : ℝ) :
    tariff total / 8 * ∑ j, sample U m j ≤ curvatureCost * energy U + winding N m := by
  unfold sample
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  have t : (Fintype.card (State N) : ℝ) = 4 * Fintype.card (Site N) := by
    simp only [State,Fintype.card_prod,Color,Spin,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [t]
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (summed_energy U) area_pos.le) le_rfl)
    (div_nonneg (tariff_nonneg total_pos.le) (by norm_num))) ?_
  unfold curvatureCost winding windingCost
  exact le_of_eq (by ring)

theorem rough (U : Field N) {m : ℝ} (h : ∀ a, m ≤ ((N a).val:ℝ)) :
    ‖(dirac U).det‖ ≤ ‖(dirac (1:Field N)).det‖ *
      exp (curvatureCost * energy U + winding N m) :=
  (absolute_bound (frame_center U) (supplied U h)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (expenses U m)) (norm_nonneg _))

theorem rough_level (U : Field N) {m : ℝ} (h : ∀ a, m ≤ ((N a).val:ℝ)) (k : ℤ) :
    ‖determinant k U‖ ≤ ‖determinant k (1:Field N)‖ *
      exp (k.natAbs * (curvatureCost * energy U + winding N m)) := by
  have e := pow_le_pow_left₀ (norm_nonneg _) (rough U h) k.natAbs
  rw [mul_pow,← Real.exp_nat_mul] at e
  unfold determinant
  split <;> simpa only [norm_pow,norm_star] using e

end LocalDet

#print axioms LocalDet.curvature_pos
#print axioms LocalDet.winding_pos
#print axioms LocalDet.winding_nn
#print axioms LocalDet.expenses
#print axioms LocalDet.rough
#print axioms LocalDet.rough_level

end FiveBox
end YMCS.Marked.FiniteLevel
