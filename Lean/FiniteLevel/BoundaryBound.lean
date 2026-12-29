import BoundaryIntegral
/-!
# Comparison of two reflected patterns, with optional increase of a shared weight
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

namespace Cut
variable (c : Cut N)

lemma conditional_eq (k : ℤ) (B : Field N) {F f g : Field N → ℝ} {a : ℝ}
    (p : ∀ U V, F (c.paste B U V) = a * (f U * g V)) :
    c.conditional k F B = (a : ℂ) * c.panel B k f g := by
  unfold conditional panel
  simp_rw [p,Complex.ofReal_mul,← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U =>
    integral_congr_ae (Filter.Eventually.of_forall fun V => by ring))

theorem compare (k : ℤ) {F A D : Field N → ℝ} (p : Continuous F) (q : Continuous A)
    (r : Continuous D)
    (h : ∀ B, ∃ (f g : Field N → ℝ) (a b : ℝ), Continuous f ∧ Continuous g ∧
       0 ≤ a ∧ a ≤ b ∧ (∀ U V, F (c.paste B U V) = a * (f U * g V)) ∧
       (∀ U V, A (c.paste B U V) = b * (f U * f V)) ∧
       (∀ U V, D (c.paste B U V) = b * (g U * g V))) :
    2 * ‖amplitude k F‖ ≤ ‖amplitude k A‖ + ‖amplitude k D‖ := by
  rw [c.total k p,c.total k q,c.total k r]
  refine mean_inequality (c.conditional_int k p) (c.conditional_int k q)
    (c.conditional_int k r) fun B => ?_
  obtain ⟨f,g,a,b,x,y,s,t,u,v,w⟩ := h B
  obtain ⟨e,_,_⟩ := c.arithmetic B k x y
  rw [c.conditional_eq k B u,c.conditional_eq k B v,c.conditional_eq k B w,
     norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg s,
     Complex.re_ofReal_mul,Complex.re_ofReal_mul,← mul_add,mul_left_comm]
  exact mul_le_mul t e (by positivity) (s.trans t)

end Cut

end SiteCut

#print axioms SiteCut.Cut.conditional_eq
#print axioms SiteCut.Cut.compare

end FiveBox
end YMCS.Marked.FiniteLevel
