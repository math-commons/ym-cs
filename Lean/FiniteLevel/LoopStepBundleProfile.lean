import LoopStepBundleGate
/-!
# Color trace and uniform control of the all-gap profile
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

def profile (v : ℝ) : ℝ := (Real.exp (3*v)+3*Real.exp (-v))/4

lemma trace_gate (v : ℝ) :
    (gate v).trace = ↑(1+3*Real.exp (-4*v)) := by
  rw [gate,prop_trace]
  push_cast
  rfl

lemma profile_eq (v : ℝ) :
    Real.exp (3*v) * (gate v).trace.re / 4 = profile v := by
  rw [trace_gate,Complex.ofReal_re,profile,mul_add,mul_one,mul_left_comm,← Real.exp_add]
  ring_nf

lemma uniform_singlet (v : ℝ) : 1/4 ≤ (gate v).trace.re / 4 := by
  rw [trace_gate,Complex.ofReal_re]
  linarith [Real.exp_pos (-4*v)]

lemma profile_min (v : ℝ) : 1 ≤ profile v := by
  unfold profile
  linarith [Real.add_one_le_exp (3*v),Real.add_one_le_exp (-v)]

lemma estimate {x y : ℝ} (a : x ≤ y) :
    Real.exp (-3*(y-x)) * profile x ≤ profile y ∧
       profile y ≤ Real.exp (3*(y-x)) * profile x := by
  unfold profile
  simp only [← mul_div_assoc, mul_add, mul_left_comm _ (3:ℝ), ← Real.exp_add]
  constructor
  · gcongr
    all_goals linarith
  · gcongr
    all_goals linarith

end Bundle
end Step

#print axioms Step.Bundle.trace_gate
#print axioms Step.Bundle.profile_eq
#print axioms Step.Bundle.uniform_singlet
#print axioms Step.Bundle.profile_min
#print axioms Step.Bundle.estimate

end YMCS.Torus.WilsonLoop.Time
