import LoopStepNearPrice
/-!
# Exact contact scaling from the compensated spectral reading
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

namespace Near
open Real

def contact (z v : ℝ) := Real.exp (-(3*z*v/2))/4

theorem scale_identity (z v d : ℝ) {t : ℝ} (u : 0 < t) :
    t^(3*z/(4*Real.pi))*Real.exp (-(3*z*d/2)) =
      Real.exp (-(3*z*(v+(d-(Real.log t/(2*Real.pi)+v)))/2)) := by
  rw [Real.rpow_def_of_pos u,← Real.exp_add]
  congr 1
  field_simp
  ring

theorem scaled {α : Type*} {f : Filter α}
    {B t d : α → ℝ} {z v : ℝ} {x : ℝ}
    (p : ∀ᶠ i in f, 0 < t i)
    (q : Tendsto (fun i => d i - (Real.log (t i)/(2*Real.pi) + v)) f (𝓝 0))
    (r : Tendsto (fun i => Real.exp (3*z*d i/2)*B i) f (𝓝 (x/4))) :
    Tendsto (fun i => t i^(3*z/(4*Real.pi))*B i) f (𝓝 (contact z v*x)) := by
  have e := ((q.const_add v).const_mul (3*z)).div_const 2
  have h := e.neg.rexp.mul r
  rw [add_zero,show Real.exp (-(3*z*v/2))*(x/4) = contact z v*x by unfold contact; ring] at h
  refine h.congr' ?_
  filter_upwards [p] with i w
  rw [← scale_identity z v (d i) w, mul_assoc,← mul_assoc (Real.exp _),← Real.exp_add,neg_add_cancel,
    Real.exp_zero,one_mul]

end Near
end Step

#print axioms Step.Near.scale_identity
#print axioms Step.Near.scaled

end YMCS.Torus.WilsonLoop.Time
