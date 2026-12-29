import BulkPressure
/-!
# Absolute Wilson determinant bounds relative to a single infinite-volume bulk scalar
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

open LatticePaths

namespace BulkFree

lemma winding_eq (N : Shape) (m : ℝ) : winding N m = windingCost * residual N m := by
  rw [winding,residual,volume,mul_assoc]

def extra (U : Field N) (m : ℝ) :=
  curvatureCost * energy U + (windingCost + 200) * residual N m

lemma extra_nn (U : Field N) (m : ℝ) : 0 ≤ extra U m :=
  add_nonneg (mul_nonneg curvature_pos.le (energy_nonneg U))
    (mul_nonneg (add_nonneg winding_pos.le (by norm_num)) (residual_nn _ _))

theorem upper_bulk (U : Field N) {m : ℝ} (h : ∀ i, m ≤ ((N i).val:ℝ)) :
    ‖(dirac U).det‖ ≤ exp (pressure * volume N + extra U m) := by
  refine (rough U h).trans ?_
  have e : exp (freeLog N) = ‖(dirac (1:Field N)).det‖ :=
    Real.exp_log (norm_pos_iff.mpr (det_ne N))
  rw [← e,← Real.exp_add,Real.exp_le_exp,winding_eq,extra]
  linarith only [(abs_le.mp (finite_pressure h)).2]

theorem both_bulk {U : Field N} (a : Cap (1/30) U)
    {m : ℝ} (h : ∀ i, m ≤ ((N i).val:ℝ)) :
    |Real.log ‖(dirac U).det‖ - pressure * volume N| ≤ multiplier * extra U m := by
  have v : |Real.log ‖(dirac U).det‖ - freeLog N| ≤
      multiplier * (curvatureCost * energy U + winding N m) := modulus a h
  refine (abs_sub_le _ (freeLog N) _).trans ((add_le_add v (finite_pressure h)).trans ?_)
  have x := le_mul_of_one_le_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 200)
    (residual_nn N m)) multiplier_ge
  rw [winding_eq,extra]
  linarith only [x]

def mainCost (N : Shape) (k : ℤ) (m : ℝ) :=
  (k.natAbs : ℝ) * (pressure * volume N + (windingCost + 200) * residual N m)

theorem upper_density (U : Field N) {m : ℝ} (h : ∀ i, m ≤ ((N i).val:ℝ))
    (β : ℝ) (k : ℤ) :
    ‖density β k U‖ ≤ exp (mainCost N k m - margin β k * energy U) := by
  have d : ‖determinant k U‖ = ‖(dirac U).det‖ ^ k.natAbs := by
    rw [determinant,norm_pow]
    split <;> simp
  rw [density,norm_mul,d,Complex.norm_real,Real.norm_eq_abs,Torus.gauge,abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (upper_bulk U h) k.natAbs)
    (exp_pos _).le).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,mainCost,margin,extra]
  congr 1
  ring

end BulkFree

end LocalDet

#print axioms LocalDet.BulkFree.winding_eq
#print axioms LocalDet.BulkFree.extra_nn
#print axioms LocalDet.BulkFree.upper_bulk
#print axioms LocalDet.BulkFree.both_bulk
#print axioms LocalDet.BulkFree.upper_density

end FiveBox
end YMCS.Marked.FiniteLevel
