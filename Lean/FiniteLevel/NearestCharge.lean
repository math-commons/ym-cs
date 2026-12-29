import NearestValue
/-!
# Absorb the polynomial filling cost and the winding error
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

def areaFactor : ℝ := (4 / slow)^4 * exp (10 * slow)
def wrapFactor : ℝ := 2 * exp (4 * slow)

lemma area_pos : 0 < areaFactor := by
  have h := slow_pos
  unfold areaFactor
  positivity

lemma wrap_pos : 0 < wrapFactor := by unfold wrapFactor; positivity

lemma length_power {x : ℝ} (a : 0 ≤ x) : x^4 ≤ (4 / slow)^4 * exp (slow * x) := by
  have h := slow_pos
  have v : x ≤ 4 / slow * exp (slow * x / 4) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h]
    linarith only [Real.add_one_le_exp (slow * x / 4)]
  have p := pow_le_pow_left₀ a v 4
  rw [mul_pow,← Real.exp_nat_mul,show (↑(4:ℕ):ℝ) * (slow * x / 4) = slow * x by
    norm_num; ring] at p
  exact p

lemma area_bound {P d : ℝ} (h : P ≤ 2*d + 4) (p : 0 ≤ P) :
    P^4 * exp (slow * (P+2)) ≤ exp (tailRate*d) * areaFactor := by
  refine (mul_le_mul_of_nonneg_right (length_power p) (exp_pos _).le).trans ?_
  rw [areaFactor,mul_left_comm (exp _),mul_assoc,← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have t : tailRate = 4 * slow := by unfold slow; ring
  rw [t]
  nlinarith [slow_pos]

lemma wrap_bound {m P d : ℝ} (h : P ≤ 2*d + 4) (q : m ≤ P) (u : 0 ≤ d) :
    2 ≤ exp (tailRate*d) * (wrapFactor * exp (-slow*m)) := by
  rw [wrapFactor,mul_assoc,← Real.exp_add,mul_left_comm,← Real.exp_add]
  apply le_mul_of_one_le_right (by norm_num)
  apply Real.one_le_exp_iff.mpr
  have t : tailRate = 4 * slow := by unfold slow; ring
  rw [t]
  nlinarith [slow_pos]

lemma defect_two (g : SU) : defect g ≤ 2 := by
  have v : ‖g.val‖ = 1 := CStarRing.norm_of_mem_unitary (asUnitary g).property
  have a := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le g.val 1) 2
  rw [v,norm_one,wilson_norm] at a
  unfold defect
  linarith

end LocalDet

#print axioms LocalDet.area_pos
#print axioms LocalDet.wrap_pos
#print axioms LocalDet.length_power
#print axioms LocalDet.area_bound
#print axioms LocalDet.wrap_bound
#print axioms LocalDet.defect_two

end FiveBox
end YMCS.Marked.FiniteLevel
