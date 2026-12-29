import WilsonSpaceLossDetector
/-!
# A localized loss bounds the exact two-axis momentum tail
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

include a

theorem error_modes : f.error K 0 =
    ∑ χ : AddChar (Plane.Base N) ℂ, (f.total N - (f.coeff χ).re) * power K χ := by
  simp_rw [error,zero_sub,loss_modes a,mul_sum,f.coeff_real,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro χ _
  apply sum_congr rfl
  intro y _
  rw [χ.map_neg_eq_inv,Complex.inv_eq_conj (χ.norm_apply y),Complex.conj_re,mul_assoc]

theorem error_tail {T ε : ℝ}
    (h : ∀ χ : AddChar (Plane.Base N) ℂ, T < momentum χ → ‖f.coeff χ‖ ≤ ε) :
    (f.total N-ε)*beyond K T ≤ f.error K 0 := by
  rw [error_modes _ a,beyond,mul_sum]
  refine sum_le_sum fun χ _ => ?_
  have d := (mode_positive a χ).1
  split
  · rename_i p
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub_left ((Complex.re_le_norm _).trans (h _ p)) _) d
  rw [mul_zero]
  exact mul_nonneg (sub_nonneg.mpr ((Complex.re_le_norm _).trans (f.coeff_bound χ))) d

#print axioms error_modes
#print axioms error_tail
end Bump
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
