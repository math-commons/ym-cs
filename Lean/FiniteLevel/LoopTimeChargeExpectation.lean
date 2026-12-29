import LoopTimeChargeSquareIdentity
/-!
# Linearity of the exact finite-volume expectation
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
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

variable (β : ℝ) (k : ℕ)

lemma expect_scale (z : ℂ) (f : Field N → ℂ) :
    expectation β k (fun U => z*f U) = z * expectation β k f := by
  unfold expectation
  simp_rw [mul_left_comm (density β k _) z,integral_const_mul,mul_div_assoc]

lemma expect_sub {f g : Field N → ℂ} (u : Continuous f) (v : Continuous g) :
    expectation β k (fun U => f U - g U) = expectation β k f - expectation β k g := by
  have a : Continuous (fun U => density β k U * f U) := (density_continuous _ _).mul u
  have b : Continuous (fun U => density β k U * g U) := (density_continuous _ _).mul v
  unfold expectation
  simp only [mul_sub]
  rw [integral_sub (a.integrable_of_hasCompactSupport (.of_compactSpace _))
    (b.integrable_of_hasCompactSupport (.of_compactSpace _)),sub_div]

lemma expect_one (d : EvenBox N) (p : 1 ≤ β) :
    expectation β k (fun _ : Field N => 1) = 1 := by
  simp only [expectation,mul_one]
  exact div_self (real_norm d p k).ne'

end Charge

#print axioms Charge.expect_scale
#print axioms Charge.expect_sub
#print axioms Charge.expect_one

end YMCS.Torus.WilsonLoop.Time
