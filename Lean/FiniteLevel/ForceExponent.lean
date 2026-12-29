import ForceSpeeds
/-!
# Quadratic action and linear force exponents have the same local envelope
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


def pure (β : ℝ) (w : ℂ) (v : ℝ) := w*(√β:ℝ)*v
def bentExp (β : ℝ) (w : ℂ) (X v : ℝ) := speed β w*v - drift β w*X

variable {R β : ℝ} {w : ℂ}
variable (r : 1 ≤ R) (b : R^2 ≤ β) (h : ‖w‖ ≤ R)
include r b h

variable {X v : ℝ} (j : 0 ≤ X) (a : X ≤ 2) (l : v^2 ≤ 2*X)

include j l
omit j in
lemma pure_size : ‖pure β w v‖ ≤ 2*R^2 + β*X/4 := by
  have p : 0 < β := (by positivity : 0 < R^2).trans_le b
  rw [pure,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos (Real.sqrt_pos.mpr p)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (Real.sqrt_nonneg _)) (abs_nonneg _)).trans ?_
  have u := sq_nonneg (4*R-√β*|v|)
  have y : (√β * |v|)^2 ≤ 2*(β*X) := by
    rw [mul_pow,sq_abs,Real.sq_sqrt p.le]
    linarith only [mul_le_mul_of_nonneg_left l p.le]
  nlinarith only [u,y]

omit l in
lemma exponent_difference :
    ‖bentExp β w X v - pure β w v‖ ≤ R^3/√β * |v| + R^2 * X := by
  rw [bentExp,pure,sub_right_comm,← sub_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg j]
  exact add_le_add (mul_le_mul_of_nonneg_right (speed_error r b h) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (drift_size r b h) j)

include a in
lemma coarse_error : ‖bentExp β w X v - pure β w v‖ ≤ 4*R^2 := by
  have p : 0 < β := (by positivity : 0 < R^2).trans_le b
  have u : R^3 / √β ≤ R^2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr p),pow_succ]
    exact mul_le_mul_of_nonneg_left ((Real.le_sqrt (by linarith) p.le).mpr b) (sq_nonneg _)
  have y : |v| ≤ 2 := by
    nlinarith only [l,sq_abs v,a,sq_nonneg (|v|-2)]
  refine (exponent_difference r b h j).trans ?_
  linarith only [mul_le_mul u y (abs_nonneg _) (sq_nonneg _),
    mul_le_mul_of_nonneg_left a (sq_nonneg R)]

#print axioms pure_size
#print axioms exponent_difference
#print axioms coarse_error

end Pulse
end YMCS.Torus.WilsonLoop.Time
