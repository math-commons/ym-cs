import WatchResponse
/-!
# A charged face bound with arbitrary spatial layer tests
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

lemma layer_uniform (L : List (Layer N i)) (d : EvenBox N) (ha : Continuous a) (lo : ∀ x, 0 ≤ a x)
    (z : ∀ s : Pattern N, score β k true a s ≤ M) (S : Finset (Place N)) :
    ‖∫ U, density β k U * ((Layer.eval L U * F.full U) * ↑(∏ e ∈ S, a (mark true e U))) ∂prior N‖ ≤ M := by
  refine le_trans (le_of_eq ?_) (strip d ha lo z F (indicator S) (fun _ => true) L)
  rw [withLayers,integralC,full_eval]
  refine congrArg Norm.norm (integral_congr_ae (ae_of_all _ fun U => ?_))
  simp [body,weighted,product,atMark,indicator,density,mul_assoc,mul_left_comm,mul_comm]
theorem layer_charge (L : List (Layer N i)) (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (w : Funded N β k D c) (v : Charge β (c+t) a) (S : Finset (Place N)) :
    ‖∫ U, density β k U * ((Layer.eval L U * F.full U) * ↑(∏ e ∈ S, a (mark true e U))) ∂prior N‖ ≤
      exp (-(t * S.card)) * ‖Z N β k‖ := by
  have u := v.boosted
  have y := F.layer_uniform L d u.cont u.lo (u.score_le d p b w) S
  have h : ∀ U : Field N, (∏ e ∈ S, boost t a (mark true e U)) =
      exp (t * S.card) * ∏ e ∈ S, a (mark true e U) := by
    intro U
    simp only [boost,prod_mul_distrib,prod_const,← Real.exp_nat_mul,mul_comm (S.card:ℝ) t]
  simp_rw [h,Complex.ofReal_mul,mul_left_comm (Layer.eval L _ * F.full _) (↑(exp (t * S.card)) : ℂ) _,
    mul_left_comm (density _ _ _) (↑(exp (t * S.card)) : ℂ) _] at y
  rw [integral_const_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)] at y
  rwa [Real.exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _),mul_comm]

#print axioms layer_uniform
#print axioms layer_charge
end Tests
end Facet
end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
