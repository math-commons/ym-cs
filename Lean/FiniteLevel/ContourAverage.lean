import ContourTilt
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
/-!
# From an arbitrary energy moment to the integrated real phase cost
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Contour

open MeasureTheory Real
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {W D A : X → ℝ} {θ V : ℝ}

lemma chord (h : 0 ≤ θ) (u : θ ≤ 1) (x : ℝ) :
    exp (θ*x) ≤ θ * exp x + (1-θ) := by
  have v := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ (0:ℝ))
    h (sub_nonneg.mpr u) (by ring)
  simpa using v

theorem average (h : 0 ≤ θ) (u : θ ≤ 1)
    (i : Integrable W μ) (j : Integrable D μ)
    (k : Integrable (fun x => D x * exp (A x)) μ)
    (pos : ∀ᵐ x ∂μ, 0 ≤ D x)
    (p : ∀ᵐ x ∂μ, W x ≤ D x * exp (θ*A x))
    (q : (∫ x, D x * exp (A x) ∂μ) ≤ exp V * (∫ x, D x ∂μ)) :
    (∫ x, W x ∂μ) ≤ exp (θ*V) * ∫ x, D x ∂μ := by
  let y := exp (θ*V)
  let z := exp (-V)
  have b : ∀ᵐ x ∂μ, W x ≤
      y * (θ*z * (D x * exp (A x)) + (1-θ) * D x) := by
    filter_upwards [pos,p] with x hx e
    refine e.trans ?_
    have r := mul_le_mul_of_nonneg_left (chord h u (A x - V))
      (mul_nonneg hx (exp_pos (θ*V)).le)
    rw [sub_eq_add_neg (A x) V, mul_add θ, exp_add (θ*A x), mul_neg, exp_neg,
        exp_add (A x) (-V)] at r
    field_simp at r
    unfold y z
    linarith only [r]
  have t := integral_mono_ae i (((k.const_mul (θ*z)).add (j.const_mul (1-θ))).const_mul y) b
  simp only [Pi.add_apply,integral_const_mul,integral_add (k.const_mul (θ*z)) (j.const_mul (1-θ))] at t
  refine t.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  refine (add_le_add_left (mul_le_mul_of_nonneg_left q
    (mul_nonneg h (exp_pos (-V)).le)) _).trans_eq ?_
  rw [mul_assoc θ, ← mul_assoc (exp (-V)), ← exp_add, neg_add_cancel, exp_zero]
  ring

#print axioms chord
#print axioms average

end YMCS.Contour
