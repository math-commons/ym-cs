import LoopStepKernel
/-!
# Signed two-path triangle with unit coefficient on the approximation error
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

namespace Fan
open Real

lemma cross {a b c : ℝ} (p : ∀ u v : ℝ, 0 ≤ a*u^2+2*b*u*v+c*v^2) :
    b ≤ √a * √c := by
  have x : 0 ≤ a := by simpa using p 1 0
  have y : 0 ≤ c := by simpa using p 0 1
  have k : b^2 ≤ a*c := by
    rcases x.eq_or_lt with e|d
    · subst a
      by_cases h : b = 0
      · simp [h]
      have q := p (-(c+1)/(2*b)) 1
      rw [zero_mul,zero_add,mul_div_cancel₀ _ (mul_ne_zero (by norm_num) h)] at q
      linarith
    apply le_of_mul_le_mul_left _ d
    linarith only [p b (-a)]
  rw [← Real.sqrt_mul x]
  exact (le_abs_self b).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt k)

theorem regularized_triangle {a b c τ : ℝ} (t : 0 ≤ τ)
    (p : ∀ u v : ℝ, -(τ*(u^2+v^2)) ≤ a*u^2+2*b*u*v+c*v^2) :
    √(a+2*b+c) ≤ √(a+τ)+√(c+τ) := by
  have q (u v : ℝ) : 0 ≤ (a+τ)*u^2+2*b*u*v+(c+τ)*v^2 := by
    linarith only [p u v]
  have x : 0 ≤ a+τ := by simpa using q 1 0
  have y : 0 ≤ c+τ := by simpa using q 0 1
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [add_sq,Real.sq_sqrt x,Real.sq_sqrt y]
  linarith only [cross q,t]

theorem approximate {a b c τ X Y : ℝ} (t : 0 ≤ τ)
    (p : ∀ u v : ℝ, -(τ*(u^2+v^2)) ≤ a*u^2+2*b*u*v+c*v^2)
    (s : a ≤ X) (r : c ≤ Y^2) (y : 0 ≤ Y) :
    √(a+2*b+c) ≤ Y+√(X+τ)+√τ := by
  have h : √(c+τ) ≤ Y+√τ := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [add_sq,Real.sq_sqrt t]
    linarith only [r,show 0 ≤ 2*Y*√τ by positivity]
  exact (regularized_triangle t p).trans <|
    (add_le_add (Real.sqrt_le_sqrt (add_le_add s le_rfl)) h).trans_eq (by ring)

end Fan

end Step

#print axioms Step.Fan.cross
#print axioms Step.Fan.regularized_triangle
#print axioms Step.Fan.approximate

end YMCS.Torus.WilsonLoop.Time
