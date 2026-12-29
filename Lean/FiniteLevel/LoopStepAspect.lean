import LoopStepWordRatio
/-!
# An inverse power bound from a single short-side deficit estimate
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

variable {β K : ℝ} {l m r s : ℕ} {i j : Axis}

/-- One-direction propagation preserves the log of the shorter side. -/
theorem aspect_floor (g : Guard N β l) (p : i ≠ j) (a : 0 < r) (b : r ≤ m)
    (u : 2*m ≤ (N i).val) (v : 2*s ≤ (N j).val) (k : 0 ≤ K)
    (size : 2*K*r ≤ β)
    (input : β*(1-R N β l i j (2*r) (2*s)) ≤ K*r) :
    Real.exp (-(2*K*m)/β) ≤ R N β l i j (2*m) (2*s) := by
  have c : 0 < β := lt_of_lt_of_le zero_lt_one g.weak
  have f := g.positive p u v
  have h := log_lower (x:=R N β l i j (2*r) (2*s)) (t:=K*r/β)
    (by positivity) (by rw [div_le_iff₀ c]; linarith) (by rw [le_div_iff₀ c]; linarith)
  have t := scale_row g p a b u v
  rw [← Real.le_log_iff_exp_le f]
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ) by positivity)
  refine le_trans ?_ t
  calc
    _ = m * (-2*(K*r/β)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

end Step

#print axioms Step.aspect_floor

end YMCS.Torus.WilsonLoop.Time
