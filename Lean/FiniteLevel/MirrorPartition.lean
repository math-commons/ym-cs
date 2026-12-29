import MirrorFloor
/-!
# A signed lower bound uniform over even boxes, with no logarithm of volume per site
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open LocalDet Near Vacuum.Forest
namespace Mirror
variable {β x y : ℝ} {P Q : Field N → ℂ} {k : ℤ}

variable {D r t : ℝ}
def lossAt (k : ℤ) (D β : ℝ) := bill k D β + 4*k.natAbs*log 26
def flatCost (k : ℤ) (D : ℝ) :=
    2*(constant k D + 8*k.natAbs*log 26 + k.natAbs*windingCost)
def toll (k : ℤ) (D β : ℝ) := flatCost k D + 9*log β

theorem signed_lower (d : EvenBox N) (p : Prices 1 D) (b : 1 ≤ β) (k : ℤ) :
    exp (-(lossAt k D β * BulkFree.volume N)) ≤ ‖Z N β k‖ := by
  have u := (positive_lower N p b k).trans (positive_le d β k)
  rw [exp_price] at u
  apply le_of_mul_le_mul_right _ (exp_pos ((4*k.natAbs*log 26) * BulkFree.volume N))
  exact le_trans (le_of_eq (by rw [← Real.exp_add,lossAt]; congr 1; ring)) u

lemma toll_nn (p : Prices 1 D) (b : 1 ≤ β) (k : ℤ) : 0 ≤ toll k D β := by
  have h := p.price
  have u := winding_pos
  have v := Real.log_nonneg b
  have a := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have y := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 26)
  have z := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 240)
  unfold toll flatCost constant
  positivity

theorem cover (d : EvenBox N) (p : Prices 1 D) (b : 1 ≤ β)
    (h : t + toll k D β ≤ margin β k * r) :
    reserve N k 0 * exp (-(margin β k * r - t) * (BulkFree.volume N / 2)) ≤ ‖Z N β k‖ := by
  refine le_trans ?_ (signed_lower d p b k)
  unfold reserve
  have q := (determinant_size N k).bound 1
  rw [exp_price] at q
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right q (exp_pos _).le) (exp_pos _).le) ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp,winding,mul_zero,Real.exp_zero,mul_one]
  unfold toll flatCost at h
  unfold lossAt bill BulkFree.volume
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (Fintype.card (Site N)) :
    (0:ℝ) ≤ _)]

#print axioms signed_lower
#print axioms toll_nn
#print axioms cover

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
