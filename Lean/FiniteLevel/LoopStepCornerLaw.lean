import LoopStepCornerRank
/-!
# Uniform positivity and exact limits of the corner law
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

namespace Bundle
open scoped Kronecker Matrix.Norms.L2Operator

def corner (s t : ℝ) := 1 - 3/4 * (1-Real.exp (-4*s)) * (1-Real.exp (-4*t))

theorem corner_eq (s t : ℝ) : crossed (gate s) (gate t) = ↑(corner s t) := by
  rw [gate,gate,two_parameters,corner]
  push_cast
  rfl

lemma corner_bounds {s t : ℝ} (a : 0 ≤ s) (b : 0 ≤ t) :
    1/4 ≤ corner s t ∧ corner s t ≤ 1 := by
  have x := Real.exp_pos (-4*s)
  have y := Real.exp_pos (-4*t)
  have w : 0 ≤ 1-Real.exp (-4*s) := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (by linarith))
  have z : 0 ≤ 1-Real.exp (-4*t) := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (by linarith))
  unfold corner
  constructor
  · linarith [mul_le_one₀ (show 1-Real.exp (-4*s) ≤ 1 by linarith) z
      (show 1-Real.exp (-4*t) ≤ 1 by linarith)]
  · linarith [mul_nonneg w z]

theorem closed_error {s t : ℝ} (a : 0 ≤ s) :
    |corner s t - (1+3*Real.exp (-4*s))/4| ≤ 3/4 * Real.exp (-4*t) := by
  have e := Real.exp_le_one_iff.mpr (show -4*s ≤ 0 by linarith)
  have p := Real.exp_pos (-4*t)
  rw [corner,abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_right e p.le,
    mul_pos (Real.exp_pos (-4*s)) p]

end Bundle

end Step

#print axioms Step.Bundle.corner_eq
#print axioms Step.Bundle.corner_bounds
#print axioms Step.Bundle.closed_error

end YMCS.Torus.WilsonLoop.Time
