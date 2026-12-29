import ForceExponent
/-!
# Absorb the perturbation into one quarter of a plaquette charge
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

variable {X v : ℝ} (j : 0 ≤ X) (a : X ≤ 2) (l : v^2 ≤ 2*X)

include j l in
lemma fine_error :
    ‖bentExp β w X v - pure β w v‖ ≤ (8*R^3/β) * Real.exp (β*X/4) := by
  have p : 0 < β := (by positivity : 0 < R^2).trans_le b
  have y : (√β*|v|)^2 ≤ 2*(β*X) := by
    rw [mul_pow,sq_abs,Real.sq_sqrt p.le]
    linarith only [mul_le_mul_of_nonneg_left l p.le]
  have u : √β*|v| + β*X ≤ 8*Real.exp (β*X/4) := by
    nlinarith only [y,sq_nonneg (√β*|v|-1),Real.add_one_le_exp (β*X/4)]
  have s : R^2 ≤ R^3 := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (sq_nonneg _) r
  refine (exponent_difference r b h j).trans ?_
  have Y : β*(R^3/√β * |v|) = R^3*(√β*|v|) := by
    rw [← mul_assoc,← mul_div_assoc,div_mul_eq_mul_div,div_eq_iff (Real.sqrt_pos.mpr p).ne']
    linear_combination -(R^3*|v|) * Real.sq_sqrt p.le
  conv_rhs => rw [div_mul_eq_mul_div]
  rw [le_div_iff₀ p,mul_comm (_ + _) β,mul_add,Y]
  linarith only [mul_le_mul_of_nonneg_left u (show 0 ≤ R^3 by positivity),
    mul_le_mul_of_nonneg_right s (mul_nonneg p.le j)]

omit r b h in
lemma exp_lip (z t : ℂ) :
    ‖Complex.exp z - Complex.exp t‖ ≤ ‖z-t‖ * Real.exp (‖z-t‖ + ‖t‖) := by
  have q : ‖Complex.exp (z-t)-1‖ ≤ ‖z-t‖ * Real.exp ‖z-t‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp (z-t) 1
  have u := mul_le_mul q (Complex.norm_exp_le_exp_norm t) (norm_nonneg _)
    (by positivity)
  rw [← norm_mul,sub_mul,one_mul,← Complex.exp_add,sub_add_cancel,
    mul_assoc,← Real.exp_add] at u
  exact u

#print axioms fine_error
#print axioms exp_lip

end Pulse
end YMCS.Torus.WilsonLoop.Time
