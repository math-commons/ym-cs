import BoundaryComparison
/-!
# Integrating conditional comparisons without a positivity assumption on the full density
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

def amplitude (k : ℤ) (F : Field N → ℝ) := ∫ U, determinant k U * (F U:ℂ) ∂prior N

theorem mean_inequality {μ : Measure (Field N)} {a b d : Field N → ℂ}
    (p : Integrable a μ) (q : Integrable b μ) (r : Integrable d μ)
    (h : ∀ z, 2 * ‖a z‖ ≤ (b z).re + (d z).re) :
    2 * ‖∫ z, a z ∂μ‖ ≤ ‖∫ z, b z ∂μ‖ + ‖∫ z, d z ∂μ‖ := by
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have qb : Integrable (fun x => (b x).re) μ := q.re
  have rd : Integrable (fun x => (d x).re) μ := r.re
  rw [← integral_const_mul]
  refine (integral_mono (p.norm.const_mul _) (qb.add rd) (fun x => h x)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add qb rd]
  have m {f : Field N → ℂ} (i : Integrable f μ) :
      (∫ x, (f x).re ∂μ) ≤ ‖∫ x, f x ∂μ‖ := by
    exact (Complex.reCLM.integral_comp_comm i).le.trans (Complex.re_le_norm _)
  exact add_le_add (m q) (m r)

namespace Cut
variable (c : Cut N)
def conditional (k : ℤ) (F : Field N → ℝ) (B : Field N) :=
  ∫ U, ∫ V, determinant k (c.paste B U V) * (F (c.paste B U V):ℂ) ∂prior N ∂prior N

lemma total (k : ℤ) {F : Field N → ℝ} (h : Continuous F) :
    amplitude k F = ∫ B, c.conditional k F B ∂prior N :=
  c.integrate ((determinant_continuous k).mul (Complex.continuous_ofReal.comp h))

lemma conditional_int (k : ℤ) {F : Field N → ℝ} (h : Continuous F) :
    Integrable (c.conditional k F) (prior N) := by
  let f := fun p : (Field N × Field N) × Field N => c.paste p.1.1 p.1.2 p.2
  have a : Continuous f := c.paste_cont continuous_fst.fst continuous_fst.snd continuous_snd
  have z := (((determinant_continuous k).comp a).mul (Complex.continuous_ofReal.comp (h.comp a))).integrable_of_hasCompactSupport (μ:=((prior N).prod (prior N)).prod (prior N))
      (.of_compactSpace _)
  exact z.integral_prod_left.integral_prod_left
end Cut

end SiteCut

#print axioms SiteCut.mean_inequality
#print axioms SiteCut.Cut.total
#print axioms SiteCut.Cut.conditional_int

end FiveBox
end YMCS.Marked.FiniteLevel
