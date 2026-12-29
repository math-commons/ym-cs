import ExactTower
open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum
open Prediction
noncomputable section
variable {M : Shape} {l : ℕ+}


open MeasureTheory
open scoped Classical

namespace Comparison
open Cells Slice

/-- A convenient closed form, including at a zero of either density. -/
structure Pair (A : ℂ) (E P : ℝ) : Prop where
  left : 0 ≤ E
  right : 0 ≤ P
  test : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → 2*r*s*‖A‖ ≤ r^2*E + s^2*P

namespace Pair
variable {A B : ℂ} {E P F Q : ℝ}

theorem bound (h : Pair A E P) : ‖A‖^2 ≤ E*P := by
  rcases h.right.eq_or_lt with p|p
  · subst P
    have e := h.test ‖A‖ (E+1) (norm_nonneg _) (by linarith [h.left])
    nlinarith [mul_nonneg (sq_nonneg ‖A‖) h.left]
  · have e := h.test P ‖A‖ p.le (norm_nonneg _)
    apply le_of_mul_le_mul_left _ p
    linarith

theorem make (he : 0 ≤ E) (hp : 0 ≤ P) (h : ‖A‖^2 ≤ E*P) : Pair A E P := by
  refine ⟨he,hp,fun r s hr hs => ?_⟩
  have nn : 0 ≤ r^2*E + s^2*P := by positivity
  have t := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 4*r^2*s^2 by positivity)
  nlinarith only [nn,t,sq_nonneg (r^2*E - s^2*P)]

theorem add (h : Pair A E P) (k : Pair B F Q) : Pair (A+B) (E+F) (P+Q) := by
  refine ⟨add_nonneg h.left k.left,add_nonneg h.right k.right,fun r s hr hs => ?_⟩
  refine (mul_le_mul_of_nonneg_left (norm_add_le A B) (by positivity : 0 ≤ 2*r*s)).trans ?_
  linarith [h.test r s hr hs,k.test r s hr hs]

theorem scale (h : Pair A E P) {z : ℝ} (hn : 0 ≤ z) :
    Pair (A*(z:ℂ)) (E*z) (P*z) := by
  refine ⟨mul_nonneg h.left hn,mul_nonneg h.right hn,fun r s hr hs => ?_⟩
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
  linarith [mul_le_mul_of_nonneg_right (h.test r s hr hs) hn]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a : X → ℂ} {e p : X → ℝ}

/-- Total variation after a common integration is bounded with
constant one. -/
theorem variation (h : ∀ x, Pair (a x) (e x) (p x))
    (ha : Integrable a μ) (he : Integrable e μ) (hp : Integrable p μ) :
    Pair ((∫ x, ‖a x‖ ∂μ : ℝ):ℂ) (∫ x, e x ∂μ) (∫ x, p x ∂μ) := by
  refine ⟨integral_nonneg fun x => (h x).left,integral_nonneg fun x => (h x).right,
    fun r s hr hs => ?_⟩
  have g := integral_mono (ha.norm.const_mul (2*r*s))
    ((he.const_mul (r^2)).add (hp.const_mul (s^2))) (fun x => (h x).test r s hr hs)
  simp only [Pi.add_apply] at g
  rw [integral_add (he.const_mul _) (hp.const_mul _)] at g
  simp only [integral_const_mul] at g
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact g

theorem integrate (h : ∀ x, Pair (a x) (e x) (p x))
    (ha : Integrable a μ) (he : Integrable e μ) (hp : Integrable p μ) :
    Pair (∫ x, a x ∂μ) (∫ x, e x ∂μ) (∫ x, p x ∂μ) := by
  have v := variation h ha he hp
  apply make v.left v.right
  have t := v.bound
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs] at t
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm a) 2).trans t

end Pair

end Comparison

end
end YMCS.Torus.Vacuum
