import MirrorSandwich
/-!
# A bounded cost per site for the comparison with half the gauge action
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

variable {D V : ℝ}
open BulkFree

def fee (k : ℤ) (D : ℝ) :=
    2 * (constant k D + 8*k.natAbs*log 26 + 2*D + 3*log 4 + 9/2)

lemma fee_nn (p : Prices 1 D) (k : ℤ) : 0 ≤ fee k D := by
  have h := p.price
  have a := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have y := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 26)
  have z := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 240)
  have w := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  unfold fee constant
  positivity

lemma reconcile (p : Prices 1 D) (k : ℤ) (v : 1 ≤ V) :
    (4*k.natAbs*log 26)*V + tileBill D β V + pairedBill k D β V ≤
      (fee k D/2 - 9/2)*V + (9/2)*log β := by
  have a := mul_nonneg (sub_nonneg.mpr v) (add_nonneg p.price
    (mul_nonneg (show (0:ℝ) ≤ 3 by norm_num) (Real.log_nonneg (show (1:ℝ) ≤ 240 by norm_num))))
  unfold tileBill pairedBill freeBill fee constant
  linarith only [a,p.price,Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)]

theorem pressure (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β) (k : ℤ) :
    price N k * (∫ U, Torus.gauge (β/2) U ∂prior N) ≤
      exp ((fee k D/2 - 9/2)*volume N + (9/2)*log β) * ‖Z N β k‖ := by
  have v : 1 ≤ volume N := by
    unfold BulkFree.volume
    exact_mod_cast Fintype.card_pos (α:=Site N)
  rw [exp_price]
  refine (mul_le_mul_of_nonneg_left (half_upper d p b) (exp_pos _).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (signed_tree d p (by linarith) k) (exp_pos _).le)
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [reconcile (β:=β) p k v]

#print axioms fee_nn
#print axioms reconcile
#print axioms pressure

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
