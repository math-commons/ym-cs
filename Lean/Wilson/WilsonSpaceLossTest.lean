import WilsonSpaceLossLow
/-!
# Parseval identity and finite low momentum bound for a positive window
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : Shape}


namespace Bump

variable (f : Bump) {K : Plane.Base N → ℂ}
    (a : LinkRP.formPositive (fun x y => K (x-y)))

def response (K : Plane.Base N → ℂ) :=
  stencil (sample N f.window) (sample N f.window) (fun x y => K (x-y))

include a

theorem response_modes : f.response K =
    ∑ χ : AddChar (Plane.Base N) ℂ, ((‖f.coeff χ‖^2 * power K χ:ℝ):ℂ) := by
  rw [response,stencil]
  simp_rw [← modes a,price_complex,Complex.conj_ofReal,mul_sum]
  simp_rw [sum_comm (s:=(univ : Finset (Plane.Base N)))
    (t:=(univ : Finset (AddChar (Plane.Base N) ℂ)))]
  apply sum_congr rfl
  intro χ _
  rw [Complex.ofReal_mul,Complex.ofReal_pow,← Complex.mul_conj']
  simp only [coeff,map_sum,map_mul,Complex.conj_ofReal,sum_mul,mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [χ.map_sub_eq_div,div_eq_mul_inv,Complex.inv_eq_conj (χ.norm_apply y),
    map_mul,starRingEnd_self_apply]
  ring

theorem response_lower {R ε : ℝ} (e : ε ≤ 1)
    (h : ∀ χ : AddChar (Plane.Base N) ℂ, momentum χ ≤ R → f.total N * (1-ε) ≤ ‖f.coeff χ‖) :
    (f.total N*(1-ε))^2 * below K R ≤ (f.response K).re := by
  rw [response_modes _ a,below,mul_sum,Complex.re_sum]
  refine sum_le_sum fun χ _ => ?_
  rw [Complex.ofReal_re]
  have z := (mode_positive a χ).1
  split
  · rw [mul_zero]
    positivity
  rename_i n
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (f.total_nonneg N) (sub_nonneg.mpr e))
      (h χ (le_of_not_gt n)) _) z

#print axioms response_modes
#print axioms response_lower
end Bump
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
