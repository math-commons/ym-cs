import LoopStepLocal
/-!
# Propagation to arbitrary larger even physical rectangles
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

namespace Step
open Reference Vacuum.Forest

variable {β ε : ℝ} {l m n r : ℕ} {i j : Axis}

/-- Lower bound from any smaller test square, with no rounding. -/
theorem propagate (g : Guard N β l) (p : i ≠ j) (a : 0 < r) (b : r ≤ m) (c : r ≤ n)
    (u : 2*m ≤ (N i).val) (v : 2*n ≤ (N j).val)
    (h : 0 ≤ ε) (d : 2*ε*(r:ℝ)^2 ≤ β)
    (q : β*(1-R N β l i j (2*r) (2*r)) ≤ ε*(r:ℝ)^2) :
    -(2*ε) * (m:ℝ) * n ≤ β * Real.log (R N β l i j (2*m) (2*n)) := by
  have e := scale_box g p a b a c u v
  have w := zero_lt_one.trans_le g.weak
  have t : 0 ≤ ε*(r:ℝ)^2/β := by positivity
  have l₁ := log_lower (x:=R N β l i j (2*r) (2*r)) t ((div_le_iff₀ w).mpr (by linarith))
    ((le_div_iff₀ w).mpr (by rwa [mul_comm _ β]))
  have l₂ := mul_le_mul_of_nonneg_left l₁ w.le
  have q₁ := mul_le_mul_of_nonneg_left l₂
    (show 0 ≤ (m:ℝ)*n by positivity)
  field_simp at q₁
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)*r by positivity)
  linarith only [q₁,mul_le_mul_of_nonneg_left e w.le]

end Step

#print axioms Step.propagate

end YMCS.Torus.WilsonLoop.Time
