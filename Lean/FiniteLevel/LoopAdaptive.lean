import LoopDetour
/-!
# Compensating the perimeter cost by an adjustable admissibility radius
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

open YMCS.Marked.FiniteLevel.FiveBox
open SiteCut SiteCut.MomentCap LocalDet SiteCut.Near Vacuum.Forest Real

namespace Adaptive
variable {L : ℕ} {β D : ℝ} {k : ℤ}


def extra (L : ℕ) := Real.log ((2:ℝ)^L + 1)

def rate (β : ℝ) (L : ℕ) := accuracy β + extra L

def cutoff (β : ℝ) (L : ℕ) := threshold β + 2 * extra L / β

lemma positive (L : ℕ) : 0 ≤ extra L := log_nonneg (le_add_of_nonneg_left (by positivity))

lemma upper (L : ℕ) : extra L ≤ L + 1 := by
  have p : (1:ℝ) ≤ 2^L := one_le_pow₀ (by norm_num)
  have y : (2:ℝ)^L + 1 ≤ 2^(L+1) := by rw [pow_succ]; linarith
  refine (log_le_log (by positivity) y).trans ?_
  rw [log_pow,Nat.cast_add,Nat.cast_one]
  exact mul_le_of_le_one_right (by positivity) (by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])

lemma budget (a : 0 < β) (m : β/2 ≤ margin β k)
    (p : accuracy β + need N β k D ≤ margin β k * threshold β) :
    rate β L + need N β k D ≤ margin β k * cutoff β L := by
  have x : extra L ≤ margin β k * (2 * extra L / β) := by
    rw [← mul_div_assoc,le_div_iff₀ a]
    linarith only [mul_le_mul_of_nonneg_right m (positive L)]
  unfold cutoff rate
  rw [mul_add]
  linarith only [x,p]

lemma price (s : 3 * Real.exp (-(accuracy β)) ≤ 1/2) :
    4 * residue (rate β L) * (2^L + 1) ≤ 24 * Real.exp (-(accuracy β)) := by
  have y : Real.exp (-(rate β L)) ≤ Real.exp (-(accuracy β)) :=
    exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_right (positive L)))
  have h := residue_small (by linarith only [s,y] : 3 * Real.exp (-(rate β L)) ≤ 1/2)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (by norm_num : (0:ℝ) ≤ 4)) (by positivity : 0 ≤ (2:ℝ)^L + 1)).trans_eq ?_
  rw [rate,neg_add,exp_add,extra,exp_neg (Real.log _),exp_log (by positivity)]
  field_simp
  ring

lemma close (s : residue (accuracy β) ≤ 1/2) : residue (rate β L) ≤ 1/2 := by
  have y : Real.exp (-(rate β L)) ≤ Real.exp (-(accuracy β)) :=
    exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_right (positive L)))
  exact le_trans (sub_le_sub_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left y
    (by norm_num : (0:ℝ) ≤ 3))) _) s

end Adaptive

#print axioms Adaptive.positive
#print axioms Adaptive.upper
#print axioms Adaptive.budget
#print axioms Adaptive.price
#print axioms Adaptive.close

end YMCS.Torus.WilsonLoop
