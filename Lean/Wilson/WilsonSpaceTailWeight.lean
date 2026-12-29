import WilsonSpaceTailMass
/-!
# Trading individual spatial increments for a positive test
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

variable (f : Bump)

def error (K : Plane.Base N → ℂ) (v : Plane.Base N) : ℝ :=
  ∑ y, f.price N y * loss K (v-y)

theorem error_eq (K : Plane.Base N → ℂ) (v : Plane.Base N) :
    f.error K v = f.total N * (K 0).re -
      (∑ y, conj (sample N f.window y) * K (v-y)).re := by
  simp only [error,total,loss,sum_mul,Complex.re_sum,← sum_sub_distrib,
    price_complex,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,mul_sub]

theorem error_control {K : Plane.Base N → ℂ}
    (a : LinkRP.formPositive (fun x y => K (x-y))) (v : Plane.Base N) :
    f.total N * loss K v ≤ 2*(f.error K v + f.error K 0) := by
  simp only [total,error,zero_sub,sum_mul,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro y _
  have e := mul_le_mul_of_nonneg_left (loss_triangle a v y) (f.price_nonneg N y)
  linarith only [e]

theorem error_small {K : Plane.Base N → ℂ} {δ : ℝ} {V : Set Area}
    (a : ∀ y, chart N y ∈ V → loss K y ≤ δ)
    (e : ∀ x, -x ∉ V → f.fn x = 0) :
    f.error K 0 ≤ f.total N * δ := by
  rw [error,total,sum_mul]
  apply sum_le_sum
  intro y _
  rw [zero_sub]
  by_cases h : chart N (-y) ∈ V
  · exact mul_le_mul_of_nonneg_left (a _ h) (f.price_nonneg N y)
  rw [map_neg] at h
  simp [price,e _ h]

#print axioms error_eq
#print axioms error_control
#print axioms error_small

end Bump
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
