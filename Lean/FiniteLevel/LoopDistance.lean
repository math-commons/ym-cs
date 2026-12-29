import LoopIdentity
/-!
# Trace variation controlled by the relative holonomy
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

lemma half_trace_diff (A B : SU) :
    ‖A.val.trace / 2 - B.val.trace / 2‖ ≤ ‖A.val - B.val‖ := by
  have h : ‖A.val.trace - B.val.trace‖ ≤ 2 * ‖A.val - B.val‖ := by
    have u : (A.val.trace.re:ℂ) = A.val.trace := Complex.conj_eq_iff_re.mp (real_trace _)
    have v : (B.val.trace.re:ℂ) = B.val.trace := Complex.conj_eq_iff_re.mp (real_trace _)
    calc
      _ = ‖(A.val.trace.re - B.val.trace.re) • (1:Block)‖ := by
        rw [norm_smul,norm_one,mul_one,← Complex.norm_real,Complex.ofReal_sub,u,v]
      _ = ‖star (A.val - B.val) + (A.val - B.val)‖ := by
        rw [sub_smul,← trace_scalar,← trace_scalar,star_sub]
        change ‖(A⁻¹).val + A.val - ((B⁻¹).val + B.val)‖ =
          ‖(A⁻¹).val - (B⁻¹).val + (A.val - B.val)‖
        rw [add_sub_add_comm]
      _ ≤ _ := by rw [two_mul]; exact (norm_add_le _ _).trans_eq (by rw [norm_star])
  rw [← sub_div,norm_div,show ‖(2:ℂ)‖ = 2 by simp,div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
  exact h

theorem trace_difference (A B D : Contour N) (U : Field N)
    (h : D.hol U = A.hol U * (B.hol U)⁻¹) :
    ‖A.value U - B.value U‖^2 ≤ 2 * (1 - (D.value U).re) := by
  have q : op.d (A.hol U) (B.hol U) = op.d (D.hol U) 1 := by
    rw [← op.right (B.hol U)⁻¹,h,mul_inv_cancel]
  have r : ‖(A.hol U).val - (B.hol U).val‖ = ‖(D.hol U).val - 1‖ := q
  rw [D.half,← wilson_norm,← r]
  exact pow_le_pow_left₀ (norm_nonneg _) (half_trace_diff _ _) 2

#print axioms half_trace_diff
#print axioms trace_difference

end YMCS.Torus.WilsonLoop
