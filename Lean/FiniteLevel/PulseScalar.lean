import PulseTune
/-!
# The scalar Gaussian comparison grows only quadratically with frequency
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


variable {β : ℝ}

def target (r : ℝ) := (Real.exp (-(2*r^2)) : ℂ)
def profile (β r : ℝ) := (Real.exp (-(4*cost β r)) : ℂ)

lemma target_le (r : ℝ) : ‖target r‖ ≤ 1 := by
  rw [target,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact neg_nonpos.mpr (by positivity)

lemma profile_le (p : 0 < β) (r : ℝ) : ‖profile β r‖ ≤ 1 := by
  rw [profile,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact neg_nonpos.mpr (by have := cost_nn p r; positivity)

lemma gaussian_error (p : 0 < β) (r : ℝ) :
    ‖profile β r - target r‖ ≤ (1/4) * r^2 / β := by
  have a := cost_nn p r
  have b := cost_le p r
  have h := exact_cost p r
  set u := cost β r
  have le : Real.exp (-(2*r^2)) ≤ Real.exp (-(4*u)) := Real.exp_le_exp.mpr (by linarith)
  have c : 4*u * Real.exp (-(4*u)) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (4*u)]
  rw [profile,target,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr le)]
  have s := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (-(2*r^2)+4*u)) (Real.exp_pos (-(4*u))).le
  rw [← Real.exp_add,show -(4*u)+(-(2*r^2)+4*u)=-(2*r^2) by ring] at s
  calc
    _ ≤ (2*u^2/β) * Real.exp (-(4*u)) := by rw [← h];linarith only [s]
    _ ≤ (1/4)*r^2/β := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ p.le
      linarith only [mul_le_mul_of_nonneg_left c a,b]

#print axioms profile_le
#print axioms gaussian_error

end Pulse
end YMCS.Torus.WilsonLoop.Time
