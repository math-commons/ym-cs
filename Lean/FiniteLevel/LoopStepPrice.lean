import LoopStepDiscount
/-!
# An absolute price for the reflected ratio with two distinct effective means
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

variable {A δ : ℝ} {X Y P Q : ℂ}

theorem ratio_price (a : 0 < A) (c : A ≤ 1) (d : δ ≤ A/2) (v : ‖Q‖ ≤ 1)
    (h : ‖X - (A:ℂ)‖ ≤ δ) (k : ‖Y - (A:ℂ)‖ ≤ δ) (b : ‖P - Q‖ ≤ δ) :
    X * Y ≠ 0 ∧ ‖P / (X * Y) - Q / (A:ℂ)^2‖ ≤ 14*δ/A^3 := by
  obtain ⟨s,t⟩ := product_discount a d h k
  have r : 0 < ‖X * Y‖ := lt_of_lt_of_le (by positivity) s
  have p : X * Y ≠ 0 := norm_pos_iff.mp r
  have q : (A:ℂ)^2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr a.ne')
  refine ⟨p,?_⟩
  rw [div_sub_div _ _ p q,
    show P*(A:ℂ)^2-(X*Y)*Q=(P-Q)*(A:ℂ)^2-Q*(X*Y-(A:ℂ)^2) by ring,
    norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg a.le]
  rw [div_le_iff₀ (by positivity)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg a.le]
  have l := mul_le_mul_of_nonneg_right b (sq_nonneg A)
  have m := (mul_le_of_le_one_left (norm_nonneg _) v).trans t
  have e := (norm_nonneg _).trans b
  refine le_trans (add_le_add l m) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right s (sq_nonneg A)) (by positivity))
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ A*δ)]

end Step

#print axioms Step.ratio_price

end YMCS.Torus.WilsonLoop.Time
