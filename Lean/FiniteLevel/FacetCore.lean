import FacetRemove
/-!
# Contraction for arbitrary products of plaquette tests with a common real envelope
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

namespace Facet

open Mirror Vacuum.Forest
namespace Tests
variable (F : Tests N) {β M c D t : ℝ} {k : ℤ} {a : ℝ → ℝ}

def full (U : Field N) := ∏ e, F.fn e U

lemma full_eval : F.full = F.eval (fun _ => true) := by
  funext U
  simp [full,eval,use]

lemma uniform (d : EvenBox N) (ha : Continuous a) (lo : ∀ x, 0 ≤ a x)
    (z : ∀ s : Pattern N, score β k true a s ≤ M) (S : Finset (Place N)) :
    ‖∫ U, density β k U * (F.full U * ↑(∏ e ∈ S, a (mark true e U))) ∂prior N‖ ≤ M := by
  refine le_trans (le_of_eq ?_) (remove d ha lo z F (indicator S) (fun _ => true))
  rw [value,integralC,full_eval]
  refine congrArg Norm.norm (integral_congr_ae (ae_of_all _ fun U => ?_))
  simp [body,weighted,product,atMark,indicator,density,mul_assoc,mul_left_comm,mul_comm]

theorem contraction (d : EvenBox N) (β : ℝ) (k : ℤ) :
    ‖∫ U, density β k U * F.full U ∂prior N‖ ≤ ‖Z N β k‖ := by
  have b : ∀ s : Pattern N, score β k true (fun _ => 1) s ≤ ‖Z N β k‖ := by
    intro s
    unfold score amplitude Z
    exact le_of_eq (congrArg Norm.norm (integral_congr_ae (ae_of_all _ fun U => by
      simp [weighted,product,atMark,density,mul_comm])))
  simpa using F.uniform d continuous_const (fun _ => zero_le_one) b ∅

theorem normalized (d : EvenBox N) (β : ℝ) (k : ℤ) :
    ‖expectation β k F.full‖ ≤ 1 := by
  rw [expectation,norm_div]
  exact div_le_one_of_le₀ (F.contraction d β k) (norm_nonneg _)

theorem charged (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (w : Funded N β k D c) (v : Charge β (c+t) a) (S : Finset (Place N)) :
    ‖expectation β k (fun U => F.full U * ↑(∏ e ∈ S, a (mark true e U)))‖ ≤
      exp (-(t * S.card)) := by
  have u := v.boosted
  have y := F.uniform d u.cont u.lo (u.score_le d p b w) S
  have h : ∀ U : Field N, (∏ e ∈ S, boost t a (mark true e U)) =
      exp (t * S.card) * ∏ e ∈ S, a (mark true e U) := by
    intro U
    simp only [boost,prod_mul_distrib,prod_const,← Real.exp_nat_mul,mul_comm (S.card:ℝ) t]
  simp_rw [h,Complex.ofReal_mul,mul_left_comm (F.full _) (↑(exp (t * S.card)) : ℂ) _,
    mul_left_comm (density _ _ _) (↑(exp (t * S.card)) : ℂ) _] at y
  rw [integral_const_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)] at y
  have z := (exp_pos _).trans_le (signed_tree (β:=β) d p (by linarith) k)
  rw [expectation,norm_div,div_le_iff₀ z,Real.exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _),mul_comm]
  exact y

#print axioms full_eval
#print axioms uniform
#print axioms contraction
#print axioms normalized
#print axioms charged
end Tests
end Facet
end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
