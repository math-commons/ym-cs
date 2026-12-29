import EvenBareGram
/-!
# Paired arithmetic mean comparison after Haar integration
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut

open Torus MeasureTheory Filter Real
open scoped Topology ComplexOrder
variable {N : Shape}

def pairedAmp (k : ℤ) (F : Field N → ℝ) := ∫ U, pairFactor k U * (F U:ℂ) ∂prior N

namespace Cut
variable (c : Cut N)
def pairedConditional (k : ℤ) (F : Field N → ℝ) (B : Field N) :=
  ∫ U, ∫ V, pairFactor k (c.paste B U V) * (F (c.paste B U V):ℂ) ∂prior N ∂prior N

lemma pairedTotal (k : ℤ) {F : Field N → ℝ} (h : Continuous F) :
    pairedAmp k F = ∫ B, c.pairedConditional k F B ∂prior N :=
  c.integrate ((pairFactor_cont k).mul (Complex.continuous_ofReal.comp h))

lemma pairedConditional_int (k : ℤ) {F : Field N → ℝ} (h : Continuous F) :
    Integrable (c.pairedConditional k F) (prior N) := by
  let f := fun p : (Field N × Field N) × Field N => c.paste p.1.1 p.1.2 p.2
  have a : Continuous f := c.paste_cont continuous_fst.fst continuous_fst.snd continuous_snd
  have z := (((pairFactor_cont k).comp a).mul (Complex.continuous_ofReal.comp (h.comp a))).integrable_of_hasCompactSupport (μ:=((prior N).prod (prior N)).prod (prior N))
      (.of_compactSpace _)
  exact z.integral_prod_left.integral_prod_left

lemma pairedConditional_eq (k : ℤ) (B : Field N) {F f g : Field N → ℝ} {a : ℝ}
    (p : ∀ U V, F (c.paste B U V) = a * (f U * g V)) :
    c.pairedConditional k F B = (a : ℂ) * c.pairedPanel B k f g := by
  unfold pairedConditional pairedPanel
  simp_rw [p,Complex.ofReal_mul,← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U =>
    integral_congr_ae (Filter.Eventually.of_forall fun V => by ring))

theorem pairedCompare (k : ℤ) {F A D : Field N → ℝ} (p : Continuous F) (q : Continuous A)
    (r : Continuous D)
    (h : ∀ B, ∃ (f g : Field N → ℝ) (a b : ℝ), Continuous f ∧ Continuous g ∧
       0 ≤ a ∧ a ≤ b ∧ (∀ U V, F (c.paste B U V) = a * (f U * g V)) ∧
       (∀ U V, A (c.paste B U V) = b * (f U * f V)) ∧
       (∀ U V, D (c.paste B U V) = b * (g U * g V))) :
    2 * ‖pairedAmp k F‖ ≤ ‖pairedAmp k A‖ + ‖pairedAmp k D‖ := by
  rw [c.pairedTotal k p,c.pairedTotal k q,c.pairedTotal k r]
  refine mean_inequality (c.pairedConditional_int k p) (c.pairedConditional_int k q)
    (c.pairedConditional_int k r) fun B => ?_
  obtain ⟨f,g,a,b,x,y,s,t,u,v,w⟩ := h B
  obtain ⟨e,_,_⟩ := c.pairedArithmetic B k x y
  rw [c.pairedConditional_eq k B u,c.pairedConditional_eq k B v,c.pairedConditional_eq k B w,
     norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg s,
     Complex.re_ofReal_mul,Complex.re_ofReal_mul,← mul_add,mul_left_comm]
  exact mul_le_mul t e (by positivity) (s.trans t)
end Cut

#print axioms Cut.pairedTotal
#print axioms Cut.pairedConditional_int
#print axioms Cut.pairedConditional_eq
#print axioms Cut.pairedCompare

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
