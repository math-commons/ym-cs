import LoopTimeChargeZeroBasis
/-!
# Positive transfer curvature above its tangent at a scalar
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.L2Operator
open YMCS.StripPrice.Cut (frame Frame)
open WilsonSlice (Mat)
variable {I : Type} [Fintype I] [DecidableEq I] {A P S : Mat I} {c : ℝ}

lemma lower_tangent {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) (n : ℕ) :
    (n+1:ℝ) * y^n * x ≤ x^(n+1) + n * y^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 0 ≤ (x^(n+1)-y^(n+1))*(x-y) := by
      rcases le_total x y with u|u
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (pow_le_pow_left₀ a u _)) (sub_nonpos.mpr u)
      exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ b u _)) (sub_nonneg.mpr u)
    push_cast
    rw [pow_succ x (n+1),pow_succ y (n+1)]
    have q := mul_le_mul_of_nonneg_right ih b
    rw [pow_succ y n] at h q ⊢
    linarith

lemma column_tangent (a : A.PosSemidef) (p : 0 ≤ c) (U : Mat I) (i : I) (n : ℕ) :
    (n+1:ℝ)*c^n*((Uᴴ * A * U) i i).re ≤
      ((Uᴴ * A^(n+1) * U) i i).re + n*c^(n+1)*((Uᴴ * U) i i).re := by
  have e : Uᴴ * A^0 * U = Uᴴ * U := by simp
  have f : Uᴴ * A^1 * U = Uᴴ * A * U := by simp
  rw [← e,← f,rayleigh_power (YMCS.StripPrice.Cut.frame a),rayleigh_power (YMCS.StripPrice.Cut.frame a),rayleigh_power (YMCS.StripPrice.Cut.frame a),
    mul_sum,mul_sum,← Finset.sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [pow_zero,pow_one]
  linarith only [mul_le_mul_of_nonneg_left (lower_tangent ((YMCS.StripPrice.Cut.frame a).nn j) p n)
    (sq_nonneg ‖((YMCS.StripPrice.Cut.frame a).Uᴴ * U) j i‖)]

end Charge

#print axioms Charge.lower_tangent
#print axioms Charge.column_tangent

end YMCS.Torus.WilsonLoop.Time
