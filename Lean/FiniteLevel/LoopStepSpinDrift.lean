import LoopStepSpinFraction
/-!
# Triplet occupation controlled by its final value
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

namespace Wind
variable {H Y : ℝ → ℝ} {ε : ℝ}

theorem Response.compare (p : Response H Y ε) {t : ℝ} (q : t ∈ Set.Icc (0:ℝ) 1) :
    H t / Y t ≤ H 1 / Y 1 + 2*ε := by
  let F (s : ℝ) := H s/Y s+(2*ε)*s
  have m : MonotoneOn F (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro x h
      obtain ⟨d,y,_⟩ := p.point h
      exact y.continuousAt.continuousWithinAt
    · intro x h
      obtain ⟨d,y,_⟩ := p.point (interior_subset h)
      exact y.differentiableAt.differentiableWithinAt
    intro x h
    obtain ⟨d,y,u⟩ := p.point (interior_subset h)
    exact y.deriv.symm ▸ u
  have h := m q (Set.right_mem_Icc.mpr zero_le_one) q.2
  unfold F at h
  linarith only [h,mul_nonneg p.nonnegative q.1]

end Wind
end Step

#print axioms Step.Wind.Response.compare

end YMCS.Torus.WilsonLoop.Time
