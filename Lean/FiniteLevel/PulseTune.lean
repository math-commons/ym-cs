import PulseQuadratic
import PulseAverage
import Mathlib.Analysis.SpecialFunctions.Arsinh
/-!
# Exact frequency matching and the quadratic cost of a hyperbolic rotation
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
def tune (β r : ℝ) := Real.arsinh (r / √β)
def cost (β r : ℝ) := Charge.fee β (tune β r)

lemma frequency (p : 0 < β) (r : ℝ) : β * Real.sinh (tune β r) = r * √β := by
  rw [tune,Real.sinh_arsinh,← mul_div_assoc,div_eq_iff (Real.sqrt_pos.mpr p).ne',
    mul_assoc,← sq,Real.sq_sqrt p.le,mul_comm]

lemma cost_nn (p : 0 < β) (r : ℝ) : 0 ≤ cost β r :=
  mul_nonneg p.le (sub_nonneg.mpr (Real.one_le_cosh _))

lemma tuned_square (p : 0 < β) (r : ℝ) :
    Real.sinh (tune β r)^2 = r^2 / β := by
  rw [tune,Real.sinh_arsinh,div_pow,Real.sq_sqrt p.le]

lemma tuned_norm (p : 0 < β) (r : ℝ) (k : ℕ) :
    (2*k*‖(tune β r:ℂ)‖)^2 ≤ 4*(k:ℝ)^2*r^2 / β := by
  have a : |tune β r| ≤ |Real.sinh (tune β r)| := by
    rw [Real.abs_sinh]
    exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
  rw [Complex.norm_real,Real.norm_eq_abs,mul_pow]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) a _) (sq_nonneg _)).trans_eq ?_
  rw [sq_abs,tuned_square p]
  ring

lemma exact_cost (p : 0 < β) (r : ℝ) :
    2 * r^2 - 4 * cost β r = 2 * (cost β r)^2 / β := by
  have u := Real.cosh_sq_sub_sinh_sq (tune β r)
  rw [tuned_square p] at u
  have h : β*(Real.cosh (tune β r))^2 - r^2 = β := by
    field_simp at u
    linarith
  unfold cost Charge.fee
  field_simp
  linarith

lemma cost_le (p : 0 < β) (r : ℝ) : cost β r ≤ r^2/2 := by
  linarith only [exact_cost p r, show 0 ≤ 2*(cost β r)^2/β by positivity]

#print axioms frequency
#print axioms tuned_norm
#print axioms exact_cost
#print axioms cost_le

end Pulse
end YMCS.Torus.WilsonLoop.Time
