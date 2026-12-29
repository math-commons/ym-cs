import ForceScale
/-!
# Uniform estimates for the two scalar coefficients on every fixed disk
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

namespace Pulse
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

variable {R β : ℝ} {w : ℂ}
variable (r : 1 ≤ R) (b : R^2 ≤ β) (h : ‖w‖ ≤ R)
include r b h

lemma drift_size : ‖drift β w‖ ≤ R^2 := by
  have p : 0 < β := (by positivity : 0 < R^2).trans_le b
  rw [drift,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
  refine (mul_le_mul_of_nonneg_left (cosh_size (wick_le r b h)) p.le).trans ?_
  rw [scaled_sq p]
  exact pow_le_pow_left₀ (norm_nonneg _) h _

lemma drift_error : ‖drift β w + w^2/2‖ ≤ R^4/β := by
  have p : 0 < β := (by positivity : 0 < R^2).trans_le b
  have y := cosh_error (wick_le r b h)
  rw [show drift β w + w^2 / 2 = (β:ℂ)*(Complex.cosh (wick β w)-1-(wick β w)^2/2) by
    rw [mul_sub,← mul_div_assoc,wick_quadratic p,drift]; ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
  refine (mul_le_mul_of_nonneg_left y p.le).trans ?_
  rw [wick_size p,div_pow,show (√β)^4 = β^2 by rw [show 4 = 2*2 by decide,
    pow_mul,Real.sq_sqrt p.le]]
  field_simp
  exact pow_le_pow_left₀ (norm_nonneg _) h _

lemma speed_error : ‖speed β w - w*(√β:ℝ)‖ ≤ R^3/√β := by
  have p : 0 < β := (by positivity : 0 < R^2).trans_le b
  rw [← wick_linear p,speed,← mul_sub,norm_mul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
  refine (mul_le_mul_of_nonneg_left (sinh_error (wick_le r b h)) p.le).trans ?_
  rw [wick_size p,div_pow,pow_succ (√β) 2,Real.sq_sqrt p.le,← mul_div_assoc,
    mul_div_mul_left _ _ p.ne']
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h _) (Real.sqrt_nonneg _)

#print axioms drift_size
#print axioms drift_error
#print axioms speed_error

end Pulse
end YMCS.Torus.WilsonLoop.Time
