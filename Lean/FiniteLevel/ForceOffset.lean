import ForceAverage
import BellWick
/-!
# Scalar error on the complex Laplace disk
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

open YMCS.Marked.FiniteLevel.Flow.Physical
variable {R β : ℝ} {w : ℂ}
variable (r : 1 ≤ R) (b : R^2 ≤ β) (h : ‖w‖ ≤ R)
include r b h

lemma offset_norm : ‖offset β w‖ ≤ amp R := by
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_neg,norm_mul,Complex.norm_ofNat]
  linarith only [drift_size r b h,sq_nonneg R]

lemma offset_error :
    ‖offset β w - Bell.gaussian 4 w‖ ≤ (4*R^4/β) * amp R := by
  have p : 0 < β := (by positivity : 0 < R^2).trans_le b
  have a : Bell.gaussian 4 w = Complex.exp (2*w^2) := by
    change Complex.exp ((↑(4:ℝ):ℂ)*w^2/2) = _
    push_cast
    congr 1
    ring
  have y : ‖-(4*drift β w)-2*w^2‖ ≤ 4*R^4/β := by
    rw [show -(4*drift β w)-2*w^2 = -4*(drift β w+w^2/2) by ring,
      norm_mul,norm_neg,Complex.norm_ofNat,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (drift_error r b h) (by norm_num)
  have u : 4*R^4/β ≤ 4*R^2 := by
    rw [div_le_iff₀ p]
    linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg R)]
  rw [a,offset]
  refine (exp_lip _ _).trans (mul_le_mul y (Real.exp_le_exp.mpr ?_)
    (Real.exp_pos _).le (by positivity))
  rw [norm_mul,Complex.norm_ofNat,norm_pow]
  linarith only [y,u,pow_le_pow_left₀ (norm_nonneg _) h 2]

lemma wick_charge (k : ℕ) :
    (2*k*‖wick β w‖)^2 ≤ 4*(k:ℝ)^2*R^2/β := by
  have p : 0 < β := (by positivity : 0 < R^2).trans_le b
  rw [mul_pow,wick_size p,div_pow,Real.sq_sqrt p.le,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ p.le
  rw [mul_pow,show (2:ℝ)^2=4 by norm_num]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h _) (by positivity)

#print axioms offset_norm
#print axioms offset_error
#print axioms wick_charge

end Pulse
end YMCS.Torus.WilsonLoop.Time
