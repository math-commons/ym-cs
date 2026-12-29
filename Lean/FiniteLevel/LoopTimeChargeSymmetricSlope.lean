import LoopTimeChargeSupport
/-!
# Both signs and an explicit square-root scale for the twist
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

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}

variable (e : (N 2).val = n+1)

variable {x : Base N} (f : Probe x m)

lemma weighted_numerator (d : EvenBox N) (p : 0 ≤ β) (k : ℕ) (t : ℝ) :
    t * |numerator e f β k| ≤ Real.exp (4*(n+1)*fee β t) * ‖Z N β k‖ := by
  rcases le_total 0 (numerator e f β k) with z|z
  · rw [abs_of_nonneg z]
    exact numerator_upper e f d p k t
  rw [abs_of_nonpos z,mul_neg,← neg_mul]
  simpa only [fee,Real.cosh_neg] using numerator_upper e f d p k (-t)

lemma angle_small (p : 1 ≤ β) (n : ℕ) :
    0 < (Real.sqrt (β*(n+1)))⁻¹ ∧ (Real.sqrt (β*(n+1)))⁻¹ ≤ 1 ∧
      4*(n+1)*fee β (Real.sqrt (β*(n+1)))⁻¹ ≤ 4 := by
  let L := β*((n:ℝ)+1)
  have b : 0 < β := by linarith
  have z : 1 ≤ L := one_le_mul_of_one_le_of_one_le p (le_add_of_nonneg_left (by positivity))
  have a : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr z
  have q : (Real.sqrt L)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ a
  have r : 0 < L := by linarith
  have y : 0 < (Real.sqrt L)⁻¹ := by positivity
  refine ⟨y,q,?_⟩
  have v := mul_le_mul_of_nonneg_left (cosh_small y.le q) (by positivity : 0 ≤ 4*L)
  rw [inv_pow,Real.sq_sqrt r.le,mul_assoc 4 L L⁻¹,mul_inv_cancel₀ r.ne',mul_one] at v
  rw [fee,← mul_assoc,show 4*((n:ℝ)+1)*β = 4*L by unfold L;ring]
  exact v

end Charge

#print axioms Charge.weighted_numerator
#print axioms Charge.angle_small

end YMCS.Torus.WilsonLoop.Time
