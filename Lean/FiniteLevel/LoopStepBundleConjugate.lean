import LoopStepBundleNorm
/-!
# A signed gate costs linearly in the deviation of the intervening column
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Bundle
open scoped Matrix.Norms.L2Operator
open Real

variable {s c : ℝ} {D : Mat}

lemma gate_diff (hc : c ≤ 1/4) (x : |s| ≤ c) : ‖gate s - 1‖ ≤ 8*c := by
  have e : gate s - 1 = ((Real.exp (-4*s)-1:ℝ):ℂ) • sym := by
    rw [gate,prop,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,sym]
    abel
  have w : |-4*s| ≤ 4*c := by rw [abs_mul]; norm_num; linarith
  rw [e,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_of_le_one_right (abs_nonneg _) sym_norm).trans ?_
  linarith [Real.abs_exp_sub_one_le (w.trans (by linarith : 4*c ≤ 1))]

lemma gate_inv (s : ℝ) : gate s * gate (-s) = 1 := by rw [← gate_add,add_neg_cancel,gate_zero]

lemma conjugate_id (s : ℝ) (D : Mat) :
    gate s * D * gate (-s) - D =
        (gate s-1) * (D-1) * gate (-s) + (D-1) * (gate (-s)-1) := by
  calc
    _ = gate s * D * gate (-s) - D + (1-gate s * gate (-s)) := by rw [gate_inv,sub_self,add_zero]
    _ = _ := by noncomm_ring

lemma conjugate_bound (hc : c ≤ 1/4) (x : |s| ≤ c) (d : ‖D‖ ≤ 1) :
    ‖gate s * D * gate (-s)‖ ≤ Real.exp (32*c*‖D-1‖) := by
  have u := gate_diff hc x
  have v := gate_diff (s := -s) hc (by rwa [abs_neg])
  have m : ‖gate (-s)‖ ≤ 3 := by
    have h := norm_le_norm_sub_add (gate (-s)) (1:Mat)
    rw [norm_one] at h
    linarith
  have a := norm_le_norm_sub_add (gate s*D*gate (-s)) D
  rw [conjugate_id] at a
  have b := norm_add_le ((gate s-1)*(D-1)*gate (-s)) ((D-1)*(gate (-s)-1))
  have h := (norm_mul_le ((gate s-1)*(D-1)) (gate (-s))).trans
    (mul_le_mul ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_right u (norm_nonneg _)))
      m (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans u) (norm_nonneg _)))
  have k := (norm_mul_le (D-1) (gate (-s)-1)).trans
    (mul_le_mul_of_nonneg_left v (norm_nonneg _))
  linarith only [a,b,h,k,d,Real.add_one_le_exp (32*c*‖D-1‖)]

end Bundle
end Step

#print axioms Step.Bundle.gate_diff
#print axioms Step.Bundle.gate_inv
#print axioms Step.Bundle.conjugate_id
#print axioms Step.Bundle.conjugate_bound

end YMCS.Torus.WilsonLoop.Time
