import LoopStepSpinDrift
/-!
# Log interaction estimate from the endpoint triplet probability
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

namespace Wind
variable {H Y P : ℝ → ℝ} {ε B : ℝ}

theorem Response.log (p : Response H Y ε) (s : 0 ≤ B)
    (w : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ y a : ℝ,
       HasDerivAt Y y t ∧ HasDerivAt P a t ∧
       |y-a*Y t| ≤ B*H t+ε*Y t) :
    |Real.log (Y 1/Y 0)-(P 1-P 0)| ≤ B*(H 1/Y 1+2*ε)+ε := by
  let F (t : ℝ) := Real.log (Y t)-P t
  let K := B*(H 1/Y 1+2*ε)+ε
  have d (t) (q : t ∈ Set.Icc (0:ℝ) 1) : DifferentiableAt ℝ F t ∧ ‖deriv F t‖ ≤ K := by
    have u := (p.weights t q).1
    obtain ⟨y,a,c,f,r⟩ := w t q
    have h : HasDerivAt F (y/Y t-a) t := (c.log u.ne').sub f
    refine ⟨h.differentiableAt,?_⟩
    unfold K
    rw [h.deriv,Real.norm_eq_abs,show y/Y t-a = (y-a*Y t)/Y t by field_simp,abs_div,abs_of_pos u]
    refine le_trans (div_le_div_of_nonneg_right r u.le) ?_
    rw [add_div,mul_div_assoc,mul_div_cancel_right₀ _ u.ne']
    exact add_le_add (mul_le_mul_of_nonneg_left (p.compare q) s) le_rfl
  have z := Set.left_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)
  have v := Set.right_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)
  have j := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t q => (d t q).1) (fun t q => (d t q).2)
    (convex_Icc (0:ℝ) 1) z v
  rw [Real.log_div (p.weights 1 v).1.ne' (p.weights 0 z).1.ne',sub_sub_sub_comm]
  simpa [F,K,Real.norm_eq_abs] using j

end Wind
end Step

#print axioms Step.Wind.Response.log

end YMCS.Torus.WilsonLoop.Time
