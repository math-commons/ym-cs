import LinkGram
/-!
# The boundary may carry any complex factor of modulus at most one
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


def integralC (k : ℤ) (F : Field N → ℂ) := ∫ U, determinant k U * (F U:ℂ) ∂prior N



namespace Cut
variable (c : Cut N)
def condC (k : ℤ) (F : Field N → ℂ) (B : Field N) :=
  ∫ U, ∫ V, determinant k (c.paste B U V) * (F (c.paste B U V):ℂ) ∂prior N ∂prior N

lemma totalC (k : ℤ) {F : Field N → ℂ} (h : Continuous F) :
    integralC k F = ∫ B, c.condC k F B ∂prior N :=
  c.integrate ((determinant_continuous k).mul h)

lemma condC_int (k : ℤ) {F : Field N → ℂ} (h : Continuous F) :
    Integrable (c.condC k F) (prior N) := by
  let f := fun p : (Field N × Field N) × Field N => c.paste p.1.1 p.1.2 p.2
  have a : Continuous f := c.paste_cont continuous_fst.fst continuous_fst.snd continuous_snd
  have z := (((determinant_continuous k).comp a).mul (h.comp a)).integrable_of_hasCompactSupport (μ:=((prior N).prod (prior N)).prod (prior N))
      (.of_compactSpace _)
  exact z.integral_prod_left.integral_prod_left


lemma condC_eq (k : ℤ) (B : Field N) {F f g : Field N → ℂ} {a : ℂ}
    (p : ∀ U V, F (c.paste B U V) = a * (f U * conj (g V))) :
    c.condC k F B = (a : ℂ) * c.sesqui B k f g := by
  unfold condC sesqui
  simp_rw [p,← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U =>
    integral_congr_ae (Filter.Eventually.of_forall fun V => by ring))

theorem comparisonC (k : ℤ) {F A D : Field N → ℂ} (p : Continuous F) (q : Continuous A)
    (r : Continuous D)
    (h : ∀ B, ∃ (f g : Field N → ℂ) (a : ℂ) (b : ℝ), Continuous f ∧ Continuous g ∧
       ‖a‖ ≤ b ∧ (∀ U V, F (c.paste B U V) = a * (f U * conj (g V))) ∧
       (∀ U V, A (c.paste B U V) = b * (f U * conj (f V))) ∧
       (∀ U V, D (c.paste B U V) = b * (g U * conj (g V)))) :
    2 * ‖integralC k F‖ ≤ ‖integralC k A‖ + ‖integralC k D‖ := by
  rw [c.totalC k p,c.totalC k q,c.totalC k r]
  refine mean_inequality (c.condC_int k p) (c.condC_int k q)
    (c.condC_int k r) fun B => ?_
  obtain ⟨f,g,a,b,x,y,t,u,v,w⟩ := h B
  obtain ⟨e,_,_⟩ := c.complex_arithmetic B k x y
  rw [c.condC_eq k B u,c.condC_eq k B v,c.condC_eq k B w,
     norm_mul,
     Complex.re_ofReal_mul,Complex.re_ofReal_mul,← mul_add,mul_left_comm]
  exact mul_le_mul t e (by positivity) ((norm_nonneg a).trans t)


end Cut
end SiteCut

#print axioms SiteCut.Cut.totalC
#print axioms SiteCut.Cut.condC_int
#print axioms SiteCut.Cut.condC_eq
#print axioms SiteCut.Cut.comparisonC

end FiveBox
end YMCS.Marked.FiniteLevel
